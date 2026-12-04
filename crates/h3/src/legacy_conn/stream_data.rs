//! Input calls: stream data, reset and STOP_SENDING.
use super::*;
use byteq::budget::{tick, Budget};

verus! {

impl LegacyH3Conn {
    pub open spec fn on_stream_data_ensures(old: LegacyH3Conn, new: LegacyH3Conn, stream_id: u64, data: &[u8], fin: bool, old_out: CapVec<Output>, new_out: CapVec<Output>, r: Ghost<nat>) -> bool {
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new_out@.len() <= old_out@.len() + MAX_OUTS
        &&& step(old, new, old_out@, new_out@)
        &&& new.goaways() == old.goaways()
        &&& frame(old, new, Some(stream_id))
        &&& stream_id % 4 != 2 ==> new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
            old_out@,
            new_out@,
        ) == seq![SpecOutput::CloseConnection { code: H3_STREAM_CREATION_ERROR }]
        &&& !old.closed() && stream_id % 4 == 0 ==> req_call(
            old,
            new,
            stream_id,
            data@,
            fin,
            added(old_out@, new_out@),
        )
        &&& !old.closed() && stream_id % 4 == 2 ==> uni_fed(
            old,
            new,
            stream_id,
            data@,
            fin,
            added(old_out@, new_out@),
        )
        &&& old.closed() || stream_id % 4 != 0 ==> new.highest_accepted() == old.highest_accepted()
        &&& old.closed() || stream_id % 4 != 2 ==> new.uni_seen() == old.uni_seen()
        // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
        // `buffered_of` (under a constant: `lemma_buffered_of`) is F, linear in the completed frame: F's excess over
        // d is carryover cat-C15-stream-parse (9b5).
        &&& r@ <= c_in() * (data@.len() + 1) + c_map() * (ht_of(old, stream_id) + 1) + c_held()
            * old.buffered_of(stream_id) + c_free() * removed_fields(old, new, stream_id) + request::c_req_new()
    }

    pub fn on_stream_data(&mut self, stream_id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            Self::on_stream_data_ensures(*old(self), *final(self), stream_id, data, fin, *old(out), *final(out), r),
    {
        self.on_stream_data_body(stream_id, data, fin, out)
    }

    /// Data on stream `stream_id` (`fin`: the peer's sending part ends after it). Its cost is linear in the bytes given,
    /// logarithmic in the tracked streams of its kind (`ht_of`, avl's `lemma_height`), plus the frame it may complete
    /// from bytes earlier calls buffered (`buffered_of`) and the trailer lines of an entry it removes (`removed_fields`).
    fn on_stream_data_body(&mut self, stream_id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + MAX_OUTS,
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).goaways() == old(self).goaways(),
            frame(*old(self), *final(self), Some(stream_id)),
            stream_id % 4 != 2 ==> final(self).peer_max_field_section() == old(
                self,
            ).peer_max_field_section(),
            !old(self).closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
                old(out)@,
                final(out)@,
            ) == seq![SpecOutput::CloseConnection { code: H3_STREAM_CREATION_ERROR }],
            !old(self).closed() && stream_id % 4 == 0 ==> req_call(
                *old(self),
                *final(self),
                stream_id,
                data@,
                fin,
                added(old(out)@, final(out)@),
            ),
            !old(self).closed() && stream_id % 4 == 2 ==> uni_fed(
                *old(self),
                *final(self),
                stream_id,
                data@,
                fin,
                added(old(out)@, final(out)@),
            ),
            old(self).closed() || stream_id % 4 != 0 ==> final(self).highest_accepted() == old(
                self,
            ).highest_accepted(),
            old(self).closed() || stream_id % 4 != 2 ==> final(self).uni_seen() == old(
                self,
            ).uni_seen(),
            // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
            // `buffered_of` (under a constant: `lemma_buffered_of`) is F, linear in the completed frame: F's excess over
            // d is carryover cat-C15-stream-parse (9b5).
            r@ <= c_in() * (data@.len() + 1) + c_map() * (ht_of(*old(self), stream_id) + 1) + c_held()
                * old(self).buffered_of(stream_id) + c_free() * removed_fields(*old(self), *final(self), stream_id)
                + request::c_req_new(),
    {
        if self.closed {
            proof {
                Self::lemma_idle(*self, out@);
            }
            return Ghost(0);
        }
        if stream_id % 4 == 0 {
            let r = self.request_data(stream_id, data, fin, out);
            proof {
                reveal(req_done);
            }
            r
        } else if stream_id % 4 == 2 {
            let r = self.uni_data(stream_id, data, fin, out);
            proof {
                reveal(uni_done);
                // At most one stream is opened per call: a uni stream's buffer is the smaller.
                reveal(c_uopen);
                assert(uni::c_uni_new() <= request::c_req_new()) by (compute_only);
            }
            r
        } else {
            // Server-initiated IDs: the peer cannot send on them (RFC 9000 §2.1); the QUIC layer
            // normally refuses such data first.
            self.close(H3_STREAM_CREATION_ERROR, out);
            // The close's output.
            Ghost(1)
        }
    }

    /// `on_stream_data` on a request stream: looks its entry up and dispatches on its state.
    pub(super) fn request_data(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            r@ <= c_in() * (data@.len() + 1) + c_map() * (ht(old(self).reqs) + 1) + c_held() * old(
                self,
            ).buffered_of(id) + c_free() * removed_fields(*old(self), *final(self), id) + request::c_req_new(),
    {
        let ghost c0 = *self;
        let ghost mut work: nat = 0;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
        }
        let (g, Ghost(cg)) = tbl_get(&self.reqs, id);
        let rx = match g {
            Some(e) => Some(e.rx_open),
            None => None,
        };
        proof {
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, id);
            work = work + cg;
            assert(c_get() == 1 && c_free() == 1 && c_join() == 6 && c_join2() == 13);
        }
        match rx {
            Some(true) => {
                let Ghost(c) = self.request_feed(id, data, fin, out);
                proof {
                    work = work + c;
                }
            },
            Some(false) => {
                let Ghost(c) = self.request_idle(id, Ghost(data@), fin, out);
                proof {
                    work = work + c;
                }
            },
            None => {
                let Ghost(c) = self.request_data_new(id, data, fin, out);
                proof {
                    work = work + c;
                }
            },
        }
        Ghost(work)
    }

    /// `request_data` for a stream no longer received (finished, or abandoned awaiting the peer's FIN or reset): nothing
    /// is output, and a FIN may forget it.
    // `out` is in the ensures only: nothing is output.
    #[allow(unused_variables)]
    pub(super) fn request_idle(&mut self, id: u64, Ghost(data): Ghost<Seq<u8>>, fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(self).req_known(id),
            !old(self).req_receiving(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data, fin),
            r@ <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + removed_fields(*old(self), *final(self), id),
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            reveal(req_done);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6 && c_join2() == 13);
            Self::lemma_idle(c0, out@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
        }
        if !fin {
            proof {
                let o = out@;
                assert(step(c0, *self, o, o));
                assert(frame(c0, *self, Some(id)));
                assert(added(o, o) == Seq::<SpecOutput>::empty());
                assert(c0.req_state(id) == Some(ReqState { fin_seen: c0.req_state(id)->0.fin_seen || fin, ..c0.req_state(id)->0 }));
                assert(req_call(c0, *self, id, data, fin, added(o, o)));
            }
            return Ghost(0);
        }
        let ghost mut work: nat = 0;
        let t = self.reqs.take();
        let (lo, got, hi, Ghost(ct)) = req_take_w(t, id);
        // The entry's box is freed here.
        let mut e = *got.unwrap();
        proof {
            work = work + ct + 1;
        }
        if e.send_open {
            e.fin_seen = true;
            let b = Box::new(e);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                assert(c0.rhist@.insert(id, req_hist_of(e)) =~= c0.rhist@);
            }
            let (j, Ghost(cp)) = req_put_w(lo, b, hi, Ghost(h));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                // The new box.
                work = work + cp + 1;
                lemma_map_put(m0, id, b);
            }
        } else {
            let (j, Ghost(cj)) = tbl_join(lo, hi, Ghost(id), Ghost(0), Ghost(h));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.remove(id));
            proof {
                lemma_req_del(m0, c0.rhist@, c0.rhist@, c0.rstate@, id);
                // `e` is dropped here.
                work = work + cj + req_frees(e);
                assert(ct <= 44 * (h + 1));
                assert(cj <= 13 * (h + 1));
                assert(h == ht(c0.reqs));
                assert(e == *m0[id]);
                assert(removed_fields(c0, *self, id) == 2 * e.trailers@.len());
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            Self::lemma_idle(*self, out@);
            lemma_added_refl(out@);
            assert(added(out@, out@) == Seq::<SpecOutput>::empty());
        }
        Ghost(work)
    }

    /// `request_data` for a stream still received: its entry is taken out, its machine fed, and the entry put back
    /// unless the request has ended both ways.
    pub(super) fn request_feed(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(self).req_receiving(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            r@ <= c_fr() * (data@.len() + 16) + 154 * (data@.len() + 16) + c_held() * old(self).buffered_of(id)
                + c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + removed_fields(
                *old(self),
                *final(self),
                id,
            ),
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        let ghost mut work: nat = 0;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6 && c_join2() == 13);
        }
        let t = self.reqs.take();
        let (lo, got, hi, Ghost(ct)) = req_take_w(t, id);
        // The entry's box is freed here.
        let mut e = *got.unwrap();
        let ghost e0 = e;
        proof {
            assert(e0 == *m0[id]);
            assert(c0.buffered_of(id) == e0.stream.buffered());
        }
        let pm = self.peer_max;
        let (closing, Ghost(cf)) = feed_req_ok(&mut e, data, fin, pm, out);
        self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
        proof {
            work = work + ct + 1 + cf;
        }
        if closing {
            // Put back, so the table's two halves are not dropped here.
            let (j, Ghost(cp)) = req_put_w(lo, Box::new(e), hi, Ghost(h));
            self.reqs = j;
            self.closed = true;
            proof {
                // The new box.
                work = work + cp + 1;
                lemma_feed_cost_put(ct, cf, cp + 1, h, data@.len(), e0.stream.buffered());
                lemma_feed_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
            }
            return Ghost(work);
        }
        if e.fin_seen && !e.send_open {
            let (j, Ghost(cj)) = tbl_join(lo, hi, Ghost(id), Ghost(0), Ghost(h));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.remove(id));
            proof {
                lemma_req_del(m0, c0.rhist@, self.rhist@, c0.rstate@, id);
                // `e` is dropped here.
                work = work + cj + req_frees(e);
                lemma_feed_cost(ct, cf, cj + req_frees(e), h, data@.len(), e0.stream.buffered(), e0.trailers@.len(), e.trailers@.len());
                assert(removed_fields(c0, *self, id) == 2 * e0.trailers@.len());
            }
        } else {
            let b = Box::new(e);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
            }
            let (j, Ghost(cp)) = req_put_w(lo, b, hi, Ghost(h));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                // The new box.
                work = work + cp + 1;
                lemma_map_put(m0, id, b);
                lemma_feed_cost_put(ct, cf, cp + 1, h, data@.len(), e0.stream.buffered());
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_feed_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
        }
        Ghost(work)
    }

    /// `request_data` for a new stream at or above our GOAWAY ID: rejected, and kept (not received, not answerable)
    /// until the peer's FIN or reset.
    pub(super) fn request_reject(&mut self, id: u64, Ghost(data): Ghost<Seq<u8>>, fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            !old(self).req_known(id),
            rejected_id(*old(self), id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data, fin),
            r@ <= c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 3 + request::c_req_new(),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        let ghost mut work: nat = 0;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_added_refl(o0);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6);
        }
        //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
        //# Upon sending a GOAWAY frame, the endpoint
        //# SHOULD explicitly cancel (see Sections 4.1.1 and 7.2.3) any requests
        //# or pushes that have identifiers greater than or equal to the one
        //# indicated, in order to clean up transport state for the affected
        //# streams.
        reject(id, fin, out);
        proof {
            // `reject`'s outputs.
            work = work + 2;
        }
        if !fin {
            proof {
                // `RequestStream::new`'s buffer, made at its final length and zero-filled (ruling R8): a constant.
                work = work + request::c_req_new();
            }
            // Kept until the peer's FIN or reset, so data in flight is ignored.
            let e = ReqEntry {
                id,
                stream: RequestStream::new(),
                rx_open: false,
                fin_seen: false,
                head: false,
                is_head: false,
                send_open: false,
                trailers: Vec::new(),
            };
            let b = Box::new(e);
            let t = self.reqs.take();
            let (lo, _none, hi, Ghost(ct)) = req_take_w(t, id);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                lemma_map_absent(m0, id);
            }
            let (j, Ghost(cp)) = req_put_w(lo, b, hi, Ghost(h));
            self.reqs = j;
            self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                // The new box.
                work = work + ct + cp + 1;
                lemma_map_put(m0, id, b);
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            reveal(req_done);
            assert(rejected_id(c0, id));
            lemma_writes_none(added(o0, out@), 3);
            assert(self.ctrl@ + Seq::<u8>::empty() =~= self.ctrl@);
            assert(self.goaways@.take(self.goaways@.len() as int) =~= self.goaways@);
        }
        Ghost(work)
    }

    /// `request_data` for a stream with no entry yet.
    pub(super) fn request_data_new(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            !old(self).req_known(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            r@ <= c_fr() * (data@.len() + 16) + 154 * (data@.len() + 16) + c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 4
                + request::c_req_new(),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        let ghost mut work: nat = 0;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_added_refl(o0);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
        }
        if let Some(g) = self.goaway {
            if id >= g {
                return self.request_reject(id, Ghost(data@), fin, out);
            }
        }
        proof {
            assert(!rejected_id(c0, id));
            // `RequestStream::new`'s buffer, made at its final length and zero-filled (ruling R8): a constant.
            work = work + request::c_req_new();
        }
        let mut e = ReqEntry {
            id,
            stream: RequestStream::new(),
            rx_open: true,
            fin_seen: false,
            head: false,
            is_head: false,
            send_open: true,
            trailers: Vec::new(),
        };
        let ghost e0 = e;
        self.highest = match self.highest {
            Some(h) => if h < id {
                Some(id)
            } else {
                Some(h)
            },
            None => Some(id),
        };
        let pm = self.peer_max;
        let (closing, Ghost(cf)) = feed_req_ok(&mut e, data, fin, pm, out);
        self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
        proof {
            work = work + cf;
        }
        if closing {
            proof {
                // `e` is dropped here (it has no box yet).
                work = work + req_frees(e);
            }
            self.closed = true;
            proof {
                lemma_new_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
            }
            return Ghost(work);
        }
        if !(e.fin_seen && !e.send_open) {
            let b = Box::new(e);
            let t = self.reqs.take();
            let (lo, _none, hi, Ghost(ct)) = req_take_w(t, id);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                lemma_map_absent(m0, id);
            }
            let (j, Ghost(cp)) = req_put_w(lo, b, hi, Ghost(h));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                // The new box.
                work = work + ct + cp + 1;
                lemma_map_put(m0, id, b);
            }
        } else {
            proof {
                // `e` is dropped here (it has no box).
                work = work + req_frees(e);
                lemma_req_del(m0, c0.rhist@, self.rhist@, c0.rstate@, id);
                lemma_map_absent(m0, id);
                lemma_map_absent(c0.rstate@, id);
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_new_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
        }
        Ghost(work)
    }

    /// `on_stream_data` on a peer uni stream: its entry (or a new one) is taken out, its machine fed, and the entry put
    /// back unless the stream ended.
    #[verifier::spinoff_prover]
    pub(super) fn uni_data(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 2,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
        ensures
            uni_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            r@ <= c_ud() * (data@.len() + 16) + uni::c_uni_frame() * old(self).buffered_of(id) + old(self).buffered_of(id)
                + c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + c_uopen(),
    {
        hide(uni::fed);
        let ghost c0 = *self;
        let ghost m0 = tv(self.unis);
        let ghost h = ht(self.unis);
        let ghost mut work: nat = 0;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_uni_get(m0, c0.uhist@, c0.uset@, id);
            assert(c_join() == 6 && c_join2() == 13);
        }
        let t = self.unis.take();
        let (lo, got, hi, Ghost(ct)) = uni_take_w(t, id);
        let mut e = match got {
            // The entry's box is freed here.
            Some(b) => *b,
            None => UniEntry { id, stream: UniStream::new() },
        };
        let ghost e_old = e;
        proof {
            assert(c0.buffered_of(id) == e_old.stream.buffered());
        }
        let mut evs: CapVec<UniEvent> = CapVec::new(data.len() / 3 + 1);
        let ghost ev0 = evs;
        let (r, Ghost(cu)) = e.stream.on_data(data, fin, &mut self.seen, &mut evs);
        self.uhist = Ghost(self.uhist@.insert(id, uni_hist_of(e)));
        proof {
            lemma_fed_facts(e_old.stream, e.stream, data@, fin, c0.seen, self.seen, ev0, evs, r, cu);
            evs.lemma_wf();
            // The box freed, and the event buffer's allocation and its `data.len() / 3 + 1` slot writes.
            work = work + ct + 2 + cu + (data@.len() / 3 + 1);
        }
        match r {
            Err(c) => {
                // Put back, so the table's two halves are not dropped here.
                let (j, Ghost(cp)) = uni_put_w(lo, Box::new(e), hi, Ghost(h));
                self.unis = j;
                self.close(c, out);
                proof {
                    // The new box, and the close's output.
                    work = work + cp + 2;
                }
            },
            Ok(()) => {
                let Ghost(ca) = self.apply_settings(&evs);
                proof {
                    lemma_settings_apply_cost(
                        ca,
                        evs@.len(),
                        uni::ev_pairs(uni::views(evs@)),
                        data@.len(),
                        e_old.stream.buffered(),
                    );
                    work = work + ca;
                }
                let Ghost(cs) = self.uni_store(e, lo, hi, fin, Ghost(m0), Ghost(c0.uhist@), Ghost(h));
                proof {
                    work = work + cs;
                }
            },
        }
        proof {
            // `evs` is dropped here: its buffer, each event's, and a visit per slot.
            work = work + 1 + evs@.len() + (data@.len() / 3 + 1);
            lemma_uni_cost(work, ct, cu, h, data@.len(), e_old.stream.buffered(), evs@.len());
            lemma_uni_done(c0, *self, *old(out), *out, id, data@, fin, e_old, e, ev0, evs, r, cu);
        }
        // A stream's `UniStream::new` buffer, made at its final length and zero-filled (ruling R8), charged whether or not
        // this call opened one: an upper bound, and it keeps the branch out of this fn's context.
        Ghost(work + c_uopen())
    }

    /// `uni_data`'s table update once the stream's call succeeded: `e` put back between `lo` and `hi`, or, at its FIN,
    /// forgotten (only a stream of unknown type ends cleanly): the halves joined and `e` dropped.
    pub(super) fn uni_store(
        &mut self,
        e: UniEntry,
        lo: Tree<Box<UniEntry>>,
        hi: Tree<Box<UniEntry>>,
        fin: bool,
        Ghost(m0): Ghost<Map<u64, Box<UniEntry>>>,
        Ghost(h0): Ghost<Map<u64, UHist>>,
        Ghost(h): Ghost<nat>,
    ) -> (r: Ghost<nat>)
        requires
            tbl(lo, 2),
            tbl(hi, 2),
            keys_lt(lo, e.id),
            keys_gt(hi, e.id),
            e.id % 4 == 2,
            ht(lo) <= h,
            ht(hi) <= h,
            tv(lo).union_prefer_right(tv(hi)) == m0.remove(e.id),
            unis_ok(m0, h0),
            uni_dom(m0, old(self).uset@),
            old(self).uhist@ == h0.insert(e.id, uni_hist_of(e)),
            !fin ==> e.stream.wf() && !e.stream.done(),
            tbl(old(self).reqs, 0),
            reqs_ok(tv(old(self).reqs), old(self).rhist@),
            req_dom(tv(old(self).reqs), old(self).rstate@),
        ensures
            tables_ok(final(self).reqs, final(self).unis, final(self).rhist@, final(self).uhist@, final(self).rstate@, final(self).uset@),
            *final(self) == (LegacyH3Conn { unis: final(self).unis, uset: final(self).uset, ..*old(self) }),
            final(self).uset@ == (if fin {
                old(self).uset@.remove(e.id)
            } else {
                old(self).uset@.insert(e.id)
            }),
            r@ <= c_join2() * (h + 1) + 2,
    {
        let ghost id = e.id;
        let ghost mut work: nat = 0;
        proof {
            assert(c_join() == 6 && c_join2() == 13);
        }
        if !fin {
            let b = Box::new(e);
            proof {
                lemma_uni_set(m0, h0, self.uset@, b);
            }
            let (j, Ghost(cp)) = uni_put_w(lo, b, hi, Ghost(h));
            self.unis = j;
            self.uset = Ghost(self.uset@.insert(id));
            proof {
                // The new box.
                work = work + cp + 1;
                lemma_map_put(m0, id, b);
                lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            }
        } else {
            let ghost us0 = self.uset@;
            let (j, Ghost(cj)) = tbl_join(lo, hi, Ghost(id), Ghost(2), Ghost(h));
            self.unis = j;
            self.uset = Ghost(self.uset@.remove(id));
            proof {
                lemma_uni_del(m0, h0, self.uhist@, us0, id);
                lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
                // `e` is dropped here: its queue's buffers.
                work = work + cj + uni_frees();
            }
        }
        Ghost(work)
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-9
    //# Implementations MUST ignore unknown or unsupported values in all
    //# extensible protocol elements.
    /// Records the peer's SETTINGS_MAX_FIELD_SECTION_SIZE (the last one); every other identifier
    /// is ignored (the QPACK settings don't matter with a dynamic table of capacity 0).
    pub(super) fn apply_settings(&mut self, evs: &CapVec<UniEvent>) -> (r: Ghost<nat>)
        requires
            evs.wf(),
        ensures
            final(self).peer_max == events_fs(uni::views(evs@), old(self).peer_max),
            *final(self) == (LegacyH3Conn { peer_max: final(self).peer_max, ..*old(self) }),
            r@ <= 1 + evs@.len() + uni::ev_pairs(uni::views(evs@)),
    {
        let ghost ev = uni::views(evs@);
        let ghost mut work: nat = 1;
        let mut k: usize = 0;
        proof {
            assert(ev.take(0) =~= Seq::<SpecUniEvent>::empty());
        }
        while k < evs.len()
            invariant
                evs.wf(),
                k <= evs@.len(),
                ev == uni::views(evs@),
                *self == (LegacyH3Conn { peer_max: self.peer_max, ..*old(self) }),
                self.peer_max == events_fs(ev.take(k as int), old(self).peer_max),
                work <= 1 + k + uni::ev_pairs(ev.take(k as int)),
            decreases evs@.len() - k,
        {
            let ghost before = self.peer_max;
            let ghost w0 = work;
            proof {
                assert(ev.take(k + 1).drop_last() =~= ev.take(k as int));
                assert(ev.take(k + 1).last() == evs@[k as int]@);
            }
            if let UniEvent::PeerSettings(v) = evs.index(k) {
                let mut j: usize = 0;
                proof {
                    assert(v@.take(0) =~= Seq::<(u64, u64)>::empty());
                }
                while j < v.len()
                    invariant
                        j <= v@.len(),
                        *self == (LegacyH3Conn { peer_max: self.peer_max, ..*old(self) }),
                        self.peer_max == pairs_fs(v@.take(j as int), before),
                        work == w0 + j,
                    decreases v@.len() - j,
                {
                    let (s, x) = v[j];
                    proof {
                        assert(v@.take(j + 1).drop_last() =~= v@.take(j as int));
                        assert(v@.take(j + 1).last() == v@[j as int]);
                    }
                    if s == SETTINGS_MAX_FIELD_SECTION_SIZE {
                        self.peer_max = Some(x);
                    }
                    j += 1;
                    proof {
                        work = work + 1;
                    }
                }
                proof {
                    assert(v@.take(v@.len() as int) =~= v@);
                }
            }
            k += 1;
            proof {
                work = work + 1;
            }
        }
        proof {
            assert(ev.take(evs@.len() as int) =~= ev);
        }
        Ghost(work)
    }

    /// Closes our sending part of request stream `id`; its entry is dropped if the request has also ended.
    pub(super) fn end_send(&mut self, id: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            old(self).req_known(id),
        ensures
            final(self).wf(),
            *final(self) == (LegacyH3Conn { reqs: final(self).reqs, rstate: final(self).rstate, ..*old(self) }),
            frame(*old(self), *final(self), Some(id)),
            !final(self).req_respondable(id),
            final(self).req_receiving(id) == old(self).req_receiving(id),
            final(self).req_known(id) ==> final(self).req_state(id) == Some(
                ReqState { send_open: false, ..old(self).req_state(id)->0 },
            ),
            r@ <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + removed_fields(*old(self), *final(self), id),
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        let ghost mut work: nat = 0;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6 && c_join2() == 13);
        }
        let t = self.reqs.take();
        let (lo, got, hi, Ghost(ct)) = req_take_w(t, id);
        // The entry's box is freed here.
        let mut e = *got.unwrap();
        proof {
            work = work + ct + 1;
        }
        e.send_open = false;
        if !e.fin_seen {
            let b = Box::new(e);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                assert(c0.rhist@.insert(id, req_hist_of(e)) =~= c0.rhist@);
            }
            let (j, Ghost(cp)) = req_put_w(lo, b, hi, Ghost(h));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                // The new box.
                work = work + cp + 1;
                lemma_map_put(m0, id, b);
            }
        } else {
            let (j, Ghost(cj)) = tbl_join(lo, hi, Ghost(id), Ghost(0), Ghost(h));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.remove(id));
            proof {
                lemma_req_del(m0, c0.rhist@, c0.rhist@, c0.rstate@, id);
                // `e` is dropped here.
                work = work + cj + req_frees(e);
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
        }
        Ghost(work)
    }

    pub open spec fn on_stream_reset_ensures(old: LegacyH3Conn, new: LegacyH3Conn, stream_id: u64, _code: u64, old_out: CapVec<Output>, new_out: CapVec<Output>, r: Ghost<nat>) -> bool {
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new_out@.len() <= old_out@.len() + MAX_OUTS
        &&& step(old, new, old_out@, new_out@)
        &&& new.goaways() == old.goaways()
        &&& frame(old, new, Some(stream_id))
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && stream_id % 4 == 2 && old.uni_known(stream_id) && critical(
            uni::kind_of_bytes(old.uni_hist(stream_id).0),
        ) ==> added(old_out@, new_out@) == seq![
            SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
        ]
        &&& !old.closed() && stream_id % 4 == 2 && !(old.uni_known(stream_id) && critical(
            uni::kind_of_bytes(old.uni_hist(stream_id).0),
        )) ==> added(old_out@, new_out@) == Seq::<SpecOutput>::empty() && !new.closed()
            && !new.uni_known(stream_id)
        &&& !old.closed() && stream_id % 4 == 0 ==> added(old_out@, new_out@) == reset_outs(
            stream_id,
            old.req_state(stream_id),
        ) && !new.closed() && !new.req_known(stream_id)
        &&& !old.closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
            old_out@,
            new_out@,
        ) == Seq::<SpecOutput>::empty() && !new.closed()
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
        // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
        &&& r@ <= c_in() + c_map() * (ht_of(old, stream_id) + 1) + c_free() * removed_fields(
            old,
            new,
            stream_id,
        )
    }

    pub fn on_stream_reset(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            Self::on_stream_reset_ensures(*old(self), *final(self), stream_id, _code, *old(out), *final(out), r),
    {
        self.on_stream_reset_body(stream_id, _code, out)
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
    //# If either control
    //# stream is closed at any point, this MUST be treated as a connection
    //# error of type H3_CLOSED_CRITICAL_STREAM.
    //= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
    //# Closure of either unidirectional stream type MUST be treated as a
    //# connection error of type H3_CLOSED_CRITICAL_STREAM.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
    //# A receiver MUST tolerate unidirectional streams being
    //# closed or reset prior to the reception of the unidirectional stream
    //# header.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-8
    //# Because new error codes can be defined without negotiation (see
    //# Section 9), use of an error code in an unexpected context or receipt
    //# of an unknown error code MUST be treated as equivalent to
    //# H3_NO_ERROR.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
    //# If a client-initiated
    //# stream terminates without enough of the HTTP message to provide a
    //# complete response, the server SHOULD abort its response stream with
    //# the error code H3_REQUEST_INCOMPLETE.
    /// The peer reset its sending part of `stream_id`. The error code changes nothing: every code
    /// is handled as H3_NO_ERROR would be. A reset peer control or QPACK stream closes the
    /// connection; any other uni stream is forgotten silently. A request stream is forgotten,
    /// and our sending part, if still open, is reset (`reset_outs`).
    fn on_stream_reset_body(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + MAX_OUTS,
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).goaways() == old(self).goaways(),
            frame(*old(self), *final(self), Some(stream_id)),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() && stream_id % 4 == 2 && old(self).uni_known(stream_id) && critical(
                uni::kind_of_bytes(old(self).uni_hist(stream_id).0),
            ) ==> added(old(out)@, final(out)@) == seq![
                SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
            ],
            !old(self).closed() && stream_id % 4 == 2 && !(old(self).uni_known(stream_id) && critical(
                uni::kind_of_bytes(old(self).uni_hist(stream_id).0),
            )) ==> added(old(out)@, final(out)@) == Seq::<SpecOutput>::empty() && !final(self).closed()
                && !final(self).uni_known(stream_id),
            !old(self).closed() && stream_id % 4 == 0 ==> added(old(out)@, final(out)@) == reset_outs(
                stream_id,
                old(self).req_state(stream_id),
            ) && !final(self).closed() && !final(self).req_known(stream_id),
            !old(self).closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
                old(out)@,
                final(out)@,
            ) == Seq::<SpecOutput>::empty() && !final(self).closed(),
            final(self).highest_accepted() == old(self).highest_accepted(),
            final(self).uni_seen() == old(self).uni_seen(),
            // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
            r@ <= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * removed_fields(
                *old(self),
                *final(self),
                stream_id,
            ),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost mut work: nat = 0;
        proof {
            lemma_added_refl(o0);
        }
        if self.closed {
            proof {
                Self::lemma_idle(*self, out@);
            }
            return Ghost(0);
        }
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            assert(c_get() == 1 && c_free() == 1 && c_join() == 6 && c_join2() == 13);
        }
        if stream_id % 4 == 2 {
            let ghost m0 = tv(self.unis);
            let ghost h = ht(self.unis);
            let (g, Ghost(cg)) = tbl_get(&self.unis, stream_id);
            proof {
                work = work + cg;
                lemma_uni_get(m0, c0.uhist@, c0.uset@, stream_id);
            }
            let k = match g {
                Some(e) => Some(e.stream.kind()),
                None => None,
            };
            match k {
                Some(UniKind::Control) | Some(UniKind::QpackEncoder) | Some(UniKind::QpackDecoder) => {
                    self.close(H3_CLOSED_CRITICAL_STREAM, out);
                    // The close's output.
                    return Ghost(work + 1);
                },
                Some(_) => {
                    let Ghost(cd) = self.reset_uni(stream_id);
                    proof {
                        work = work + cd;
                    }
                },
                None => {},
            }
        } else if stream_id % 4 == 0 {
            let Ghost(cr) = self.reset_req(stream_id, out);
            proof {
                work = work + cr;
            }
        }
        proof {
            if added(o0, out@).len() == 0 {
                Self::lemma_idle(c0, o0);
            }
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
        }
        Ghost(work)
    }

    /// `on_stream_reset` on a tracked uni stream of no critical type: it is forgotten (the halves joined, the entry
    /// dropped).
    pub(super) fn reset_uni(&mut self, id: u64) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 2,
            old(self).uset@.contains(id),
        ensures
            final(self).wf(),
            *final(self) == (LegacyH3Conn { unis: final(self).unis, uset: final(self).uset, ..*old(self) }),
            final(self).uset@ == old(self).uset@.remove(id),
            r@ <= c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + 3,
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.unis);
        let ghost h = ht(self.unis);
        let ghost mut work: nat = 0;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_uni_get(m0, c0.uhist@, c0.uset@, id);
            assert(c_join2() == 13);
        }
        let t = self.unis.take();
        let (lo, _e, hi, Ghost(ct)) = uni_take_w(t, id);
        let (j, Ghost(cj)) = tbl_join(lo, hi, Ghost(id), Ghost(2), Ghost(h));
        self.unis = j;
        self.uset = Ghost(self.uset@.remove(id));
        proof {
            lemma_uni_del(m0, c0.uhist@, c0.uhist@, c0.uset@, id);
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            // The entry is dropped here: its box and its queue's buffers.
            work = work + ct + cj + 1 + uni_frees();
        }
        Ghost(work)
    }

    /// `on_stream_reset` on a request stream: it is forgotten, and our sending part, if still open, is reset
    /// (`reset_outs`).
    pub(super) fn reset_req(&mut self, id: u64, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
        ensures
            final(self).wf(),
            *final(self) == (LegacyH3Conn { reqs: final(self).reqs, rstate: final(self).rstate, ..*old(self) }),
            final(self).rstate@ == old(self).rstate@.remove(id),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + 1,
            extends(old(out)@, final(out)@),
            added(old(out)@, final(out)@) == reset_outs(id, old(self).req_state(id)),
            outs_ok(added(old(out)@, final(out)@), false),
            writes_on(added(old(out)@, final(out)@), 3) == Seq::<u8>::empty(),
            r@ <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 5 + removed_fields(
                *old(self),
                *final(self),
                id,
            ),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        let ghost mut work: nat = 0;
        proof {
            lemma_added_refl(o0);
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join2() == 13);
        }
        let t = self.reqs.take();
        let (lo, got, hi, Ghost(ct)) = req_take_w(t, id);
        let (j, Ghost(cj)) = tbl_join(lo, hi, Ghost(id), Ghost(0), Ghost(h));
        self.reqs = j;
        proof {
            work = work + ct + cj;
            lemma_map_absent(m0, id);
            lemma_map_absent(c0.rstate@, id);
        }
        if let Some(b) = got {
            let e = *b;
            proof {
                lemma_req_del(m0, c0.rhist@, c0.rhist@, c0.rstate@, id);
            }
            self.rstate = Ghost(self.rstate@.remove(id));
            if e.send_open {
                let code = if e.fin_seen {
                    H3_REQUEST_CANCELLED
                } else {
                    H3_REQUEST_INCOMPLETE
                };
                let w = Output::ResetStream { stream_id: id, code };
                out.push(w);
                proof {
                    lemma_added_push(o0, o0, w);
                    assert(added(o0, out@) =~= seq![w@]);
                    lemma_writes_one(w@, 3);
                    // The output.
                    work = work + 1;
                }
            }
            proof {
                // `e` is dropped here, and its box above.
                work = work + 1 + req_frees(e);
                assert(removed_fields(c0, *self, id) == 2 * e.trailers@.len());
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            assert(writes_on(Seq::<SpecOutput>::empty(), 3) == Seq::<u8>::empty());
        }
        Ghost(work)
    }

    pub open spec fn on_stop_sending_ensures(old: LegacyH3Conn, new: LegacyH3Conn, stream_id: u64, _code: u64, old_out: CapVec<Output>, new_out: CapVec<Output>, r: Ghost<nat>) -> bool {
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new_out@.len() <= old_out@.len() + MAX_OUTS
        &&& step(old, new, old_out@, new_out@)
        &&& new.goaways() == old.goaways()
        &&& frame(old, new, Some(stream_id))
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && stream_id == 3 ==> added(old_out@, new_out@) == seq![
            SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
        ]
        &&& !old.closed() ==> !new.req_respondable(stream_id)
        &&& !old.closed() && stream_id != 3 ==> added(old_out@, new_out@) == Seq::<
            SpecOutput,
        >::empty() && !new.closed() && new.req_receiving(stream_id) == old.req_receiving(stream_id) && (new.req_known(stream_id) ==> old.req_known(
            stream_id,
        ) && new.req_state(stream_id) == Some(
            ReqState { send_open: false, ..old.req_state(stream_id)->0 },
        ))
        &&& new.req_hist(stream_id) == old.req_hist(stream_id)
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
        // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
        &&& r@ <= c_in() + c_map() * (ht_of(old, stream_id) + 1) + c_free() * removed_fields(
            old,
            new,
            stream_id,
        )
    }

    pub fn on_stop_sending(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            Self::on_stop_sending_ensures(*old(self), *final(self), stream_id, _code, *old(out), *final(out), r),
    {
        self.on_stop_sending_body(stream_id, _code, out)
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
    //# The
    //# sender MUST NOT close the control stream, and the receiver MUST NOT
    //# request that the sender close the control stream.
    /// The peer sent STOP_SENDING for our sending part of `stream_id`; the error code changes
    /// nothing (RFC 9114 §8). On our control stream it is a request to close a critical stream:
    /// H3_CLOSED_CRITICAL_STREAM. On a request stream, the pending response is dropped (the QUIC
    /// layer answers with RESET_STREAM, RFC 9000 §3.5); the request is still received.
    fn on_stop_sending_body(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + MAX_OUTS,
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).goaways() == old(self).goaways(),
            frame(*old(self), *final(self), Some(stream_id)),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() && stream_id == 3 ==> added(old(out)@, final(out)@) == seq![
                SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
            ],
            !old(self).closed() ==> !final(self).req_respondable(stream_id),
            !old(self).closed() && stream_id != 3 ==> added(old(out)@, final(out)@) == Seq::<
                SpecOutput,
            >::empty() && !final(self).closed() && final(self).req_receiving(stream_id) == old(
                self,
            ).req_receiving(stream_id) && (final(self).req_known(stream_id) ==> old(self).req_known(
                stream_id,
            ) && final(self).req_state(stream_id) == Some(
                ReqState { send_open: false, ..old(self).req_state(stream_id)->0 },
            )),
            final(self).req_hist(stream_id) == old(self).req_hist(stream_id),
            final(self).highest_accepted() == old(self).highest_accepted(),
            final(self).uni_seen() == old(self).uni_seen(),
            // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
            r@ <= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * removed_fields(
                *old(self),
                *final(self),
                stream_id,
            ),
    {
        let ghost c0 = *self;
        if self.closed {
            proof {
                Self::lemma_idle(*self, out@);
            }
            return Ghost(0);
        }
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, stream_id);
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, 3);
            assert(c_get() == 1 && c_free() == 1);
        }
        if stream_id == 3 {
            self.close(H3_CLOSED_CRITICAL_STREAM, out);
            // The close's output.
            return Ghost(1);
        }
        if stream_id % 4 != 0 {
            // No request stream: request keys are 0 mod 4 (`tbl(reqs, 0)`).
            proof {
                Self::lemma_idle(*self, out@);
            }
            return Ghost(0);
        }
        let ghost mut work: nat = 0;
        let (g, Ghost(cg)) = tbl_get(&self.reqs, stream_id);
        let known = g.is_some();
        proof {
            work = work + cg;
        }
        if known {
            let Ghost(ce) = self.end_send(stream_id);
            proof {
                work = work + ce;
            }
        }
        proof {
            Self::lemma_idle(*self, out@);
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
        }
        Ghost(work)
    }

}

/// `UniStream::new`'s cost, `uni::c_uni_new()`: its buffer, made at its final length and zero-filled (ruling R8).
/// Opaque, so `uni_data`'s context holds a constant, not its value (revealed where it is compared).
#[verifier::opaque]
pub(super) open spec fn c_uopen() -> nat {
    uni::c_uni_new()
}

// =============================================================================
// The budget forms (FD-7): each fn above that returns a `Ghost<nat>` cost, with its cost taken from the budget. A bound
// that reads `removed_fields` (the call's post-state) is required as `held_fields` (its pre-state form,
// `lemma_removed_held`) and ensured verbatim.
// =============================================================================
impl LegacyH3Conn {
    /// `on_stream_data_ensures` with the budget's drop `spent` in place of the returned cost.
    pub open spec fn on_stream_data_ensures_b(old: LegacyH3Conn, new: LegacyH3Conn, stream_id: u64, data: &[u8], fin: bool, old_out: CapVec<Output>, new_out: CapVec<Output>, spent: int) -> bool {
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new_out@.len() <= old_out@.len() + MAX_OUTS
        &&& step(old, new, old_out@, new_out@)
        &&& new.goaways() == old.goaways()
        &&& frame(old, new, Some(stream_id))
        &&& stream_id % 4 != 2 ==> new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
            old_out@,
            new_out@,
        ) == seq![SpecOutput::CloseConnection { code: H3_STREAM_CREATION_ERROR }]
        &&& !old.closed() && stream_id % 4 == 0 ==> req_call(
            old,
            new,
            stream_id,
            data@,
            fin,
            added(old_out@, new_out@),
        )
        &&& !old.closed() && stream_id % 4 == 2 ==> uni_fed(
            old,
            new,
            stream_id,
            data@,
            fin,
            added(old_out@, new_out@),
        )
        &&& old.closed() || stream_id % 4 != 0 ==> new.highest_accepted() == old.highest_accepted()
        &&& old.closed() || stream_id % 4 != 2 ==> new.uni_seen() == old.uni_seen()
        // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
        // `buffered_of` (under a constant: `lemma_buffered_of`) is F, linear in the completed frame: F's excess over
        // d is carryover cat-C15-stream-parse (9b5).
        &&& spent <= c_in() * (data@.len() + 1) + c_map() * (ht_of(old, stream_id) + 1) + c_held()
            * old.buffered_of(stream_id) + c_free() * removed_fields(old, new, stream_id) + request::c_req_new()
    }

    /// `on_stream_data` on the Budget API. Its requires reads `held_fields` where the ensures reads `removed_fields`.
    pub fn on_stream_data_b(&mut self, stream_id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_in() * (data@.len() + 1) + c_map() * (ht_of(*old(self), stream_id) + 1) + c_held()
                * old(self).buffered_of(stream_id) + c_free() * held_fields(*old(self), stream_id) + request::c_req_new(),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            Self::on_stream_data_ensures_b(*old(self), *final(self), stream_id, data, fin, *old(out), *final(out), old(bud).n() - final(bud).n()),
    {
        self.on_stream_data_body_b(stream_id, data, fin, out, Tracked(bud))
    }

    /// `on_stream_data_body` on the Budget API.
    fn on_stream_data_body_b(&mut self, stream_id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_in() * (data@.len() + 1) + c_map() * (ht_of(*old(self), stream_id) + 1) + c_held()
                * old(self).buffered_of(stream_id) + c_free() * held_fields(*old(self), stream_id) + request::c_req_new(),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + MAX_OUTS,
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).goaways() == old(self).goaways(),
            frame(*old(self), *final(self), Some(stream_id)),
            stream_id % 4 != 2 ==> final(self).peer_max_field_section() == old(
                self,
            ).peer_max_field_section(),
            !old(self).closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
                old(out)@,
                final(out)@,
            ) == seq![SpecOutput::CloseConnection { code: H3_STREAM_CREATION_ERROR }],
            !old(self).closed() && stream_id % 4 == 0 ==> req_call(
                *old(self),
                *final(self),
                stream_id,
                data@,
                fin,
                added(old(out)@, final(out)@),
            ),
            !old(self).closed() && stream_id % 4 == 2 ==> uni_fed(
                *old(self),
                *final(self),
                stream_id,
                data@,
                fin,
                added(old(out)@, final(out)@),
            ),
            old(self).closed() || stream_id % 4 != 0 ==> final(self).highest_accepted() == old(
                self,
            ).highest_accepted(),
            old(self).closed() || stream_id % 4 != 2 ==> final(self).uni_seen() == old(
                self,
            ).uni_seen(),
            // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
            // `buffered_of` (under a constant: `lemma_buffered_of`) is F, linear in the completed frame: F's excess over
            // d is carryover cat-C15-stream-parse (9b5).
            old(bud).n() - final(bud).n() <= c_in() * (data@.len() + 1) + c_map() * (ht_of(*old(self), stream_id) + 1) + c_held()
                * old(self).buffered_of(stream_id) + c_free() * removed_fields(*old(self), *final(self), stream_id)
                + request::c_req_new(),
    {
        if self.closed {
            proof {
                Self::lemma_idle(*self, out@);
            }
            return;
        }
        if stream_id % 4 == 0 {
            self.request_data_b(stream_id, data, fin, out, Tracked(bud));
            proof {
                reveal(req_done);
            }
        } else if stream_id % 4 == 2 {
            proof {
                // At most one stream is opened per call: a uni stream's buffer is the smaller.
                reveal(c_uopen);
                assert(uni::c_uni_new() <= request::c_req_new()) by (compute_only);
            }
            self.uni_data_b(stream_id, data, fin, out, Tracked(bud));
            proof {
                reveal(uni_done);
            }
        } else {
            // Server-initiated IDs: the peer cannot send on them (RFC 9000 §2.1); the QUIC layer
            // normally refuses such data first.
            self.close(H3_STREAM_CREATION_ERROR, out);
            // The close's output.
            tick(Tracked(bud), 1);
        }
    }

    /// `request_data` on the Budget API.
    pub(super) fn request_data_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_in() * (data@.len() + 1) + c_map() * (ht(old(self).reqs) + 1) + c_held() * old(
                self,
            ).buffered_of(id) + c_free() * held_fields(*old(self), id) + request::c_req_new(),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= c_in() * (data@.len() + 1) + c_map() * (ht(old(self).reqs) + 1) + c_held() * old(
                self,
            ).buffered_of(id) + c_free() * removed_fields(*old(self), *final(self), id) + request::c_req_new(),
    {
        let ghost c0 = *self;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
        }
        let g = tbl_get_b(&self.reqs, id, Tracked(bud));
        let rx = match g {
            Some(e) => Some(e.rx_open),
            None => None,
        };
        proof {
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, id);
            assert(c_get() == 1 && c_free() == 1 && c_join() == 6 && c_join2() == 13);
        }
        match rx {
            Some(true) => {
                self.request_feed_b(id, data, fin, out, Tracked(bud));
            },
            Some(false) => {
                self.request_idle_b(id, Ghost(data@), fin, out, Tracked(bud));
            },
            None => {
                self.request_data_new_b(id, data, fin, out, Tracked(bud));
            },
        }
    }

    /// `request_idle` on the Budget API.
    // `out` is in the ensures only: nothing is output.
    #[allow(unused_variables)]
    pub(super) fn request_idle_b(&mut self, id: u64, Ghost(data): Ghost<Seq<u8>>, fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + held_fields(*old(self), id),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(self).req_known(id),
            !old(self).req_receiving(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data, fin),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + removed_fields(*old(self), *final(self), id),
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            reveal(req_done);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6 && c_join2() == 13);
            Self::lemma_idle(c0, out@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
        }
        if !fin {
            proof {
                let o = out@;
                assert(step(c0, *self, o, o));
                assert(frame(c0, *self, Some(id)));
                assert(added(o, o) == Seq::<SpecOutput>::empty());
                assert(c0.req_state(id) == Some(ReqState { fin_seen: c0.req_state(id)->0.fin_seen || fin, ..c0.req_state(id)->0 }));
                assert(req_call(c0, *self, id, data, fin, added(o, o)));
            }
            return;
        }
        let t = self.reqs.take();
        let (lo, got, hi) = req_take_w_b(t, id, Tracked(bud));
        // The entry's box is freed here.
        let mut e = *got.unwrap();
        tick(Tracked(bud), 1);
        if e.send_open {
            e.fin_seen = true;
            let b = Box::new(e);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                assert(c0.rhist@.insert(id, req_hist_of(e)) =~= c0.rhist@);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            tick(Tracked(bud), 1);
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                lemma_map_put(m0, id, b);
            }
        } else {
            let j = tbl_join_b(lo, hi, Ghost(id), Ghost(0), Ghost(h), Tracked(bud));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.remove(id));
            proof {
                lemma_req_del(m0, c0.rhist@, c0.rhist@, c0.rstate@, id);
                assert(e == *m0[id]);
                assert(removed_fields(c0, *self, id) == 2 * e.trailers@.len());
            }
            // `e` is dropped here.
            req_frees_b(&e, Tracked(bud));
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            Self::lemma_idle(*self, out@);
            lemma_added_refl(out@);
            assert(added(out@, out@) == Seq::<SpecOutput>::empty());
        }
    }

    /// `request_feed` on the Budget API.
    pub(super) fn request_feed_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_fr() * (data@.len() + 16) + 154 * (data@.len() + 16) + c_held() * old(self).buffered_of(id)
                + c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + held_fields(*old(self), id),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(self).req_receiving(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= c_fr() * (data@.len() + 16) + 154 * (data@.len() + 16) + c_held() * old(self).buffered_of(id)
                + c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + removed_fields(
                *old(self),
                *final(self),
                id,
            ),
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        let ghost n0 = bud.n();
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6 && c_join2() == 13);
        }
        let t = self.reqs.take();
        let (lo, got, hi) = req_take_w_b(t, id, Tracked(bud));
        // The entry's box is freed here.
        let mut e = *got.unwrap();
        tick(Tracked(bud), 1);
        let ghost e0 = e;
        proof {
            assert(e0 == *m0[id]);
            assert(c0.buffered_of(id) == e0.stream.buffered());
            assert(held_fields(c0, id) == 2 * e0.trailers@.len());
        }
        let pm = self.peer_max;
        let closing = feed_req_ok_b(&mut e, data, fin, pm, out, Tracked(bud));
        self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
        let ghost n1 = bud.n();
        proof {
            assert(n0 - n1 <= c_take() * (h + 1) + 1 + c_fr() * (data@.len() + 16) + c_frb() * e0.stream.buffered());
        }
        if closing {
            // Put back, so the table's two halves are not dropped here.
            let j = req_put_w_b(lo, Box::new(e), hi, Ghost(h), Tracked(bud));
            // The new box.
            tick(Tracked(bud), 1);
            self.reqs = j;
            self.closed = true;
            proof {
                lemma_feed_cost_put(c_take() * (h + 1), c_fr() * (data@.len() + 16) + c_frb() * e0.stream.buffered(), c_join() * (h + 1) + 1, h, data@.len(), e0.stream.buffered());
                lemma_feed_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
            }
            return;
        }
        if e.fin_seen && !e.send_open {
            let j = tbl_join_b(lo, hi, Ghost(id), Ghost(0), Ghost(h), Tracked(bud));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.remove(id));
            proof {
                lemma_req_del(m0, c0.rhist@, self.rhist@, c0.rstate@, id);
                lemma_feed_cost(c_take() * (h + 1), c_fr() * (data@.len() + 16) + c_frb() * e0.stream.buffered(), c_join2() * (h + 1) + req_frees(e), h, data@.len(), e0.stream.buffered(), e0.trailers@.len(), e.trailers@.len());
                assert(removed_fields(c0, *self, id) == 2 * e0.trailers@.len());
            }
            // `e` is dropped here.
            req_frees_b(&e, Tracked(bud));
        } else {
            let b = Box::new(e);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            tick(Tracked(bud), 1);
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                lemma_map_put(m0, id, b);
                lemma_feed_cost_put(c_take() * (h + 1), c_fr() * (data@.len() + 16) + c_frb() * e0.stream.buffered(), c_join() * (h + 1) + 1, h, data@.len(), e0.stream.buffered());
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_feed_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
        }
    }

    /// `request_reject` on the Budget API.
    pub(super) fn request_reject_b(&mut self, id: u64, Ghost(data): Ghost<Seq<u8>>, fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 3 + request::c_req_new(),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            !old(self).req_known(id),
            rejected_id(*old(self), id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data, fin),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 3 + request::c_req_new(),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_added_refl(o0);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6);
        }
        //= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
        //# Upon sending a GOAWAY frame, the endpoint
        //# SHOULD explicitly cancel (see Sections 4.1.1 and 7.2.3) any requests
        //# or pushes that have identifiers greater than or equal to the one
        //# indicated, in order to clean up transport state for the affected
        //# streams.
        reject(id, fin, out);
        // `reject`'s outputs.
        tick(Tracked(bud), 2);
        if !fin {
            // `RequestStream::new`'s buffer, made at its final length and zero-filled (ruling R8): a constant.
            tick_req_new(Tracked(bud));
            // Kept until the peer's FIN or reset, so data in flight is ignored.
            let e = ReqEntry {
                id,
                stream: RequestStream::new(),
                rx_open: false,
                fin_seen: false,
                head: false,
                is_head: false,
                send_open: false,
                trailers: Vec::new(),
            };
            let b = Box::new(e);
            let t = self.reqs.take();
            let (lo, _none, hi) = req_take_w_b(t, id, Tracked(bud));
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                lemma_map_absent(m0, id);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            tick(Tracked(bud), 1);
            self.reqs = j;
            self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                lemma_map_put(m0, id, b);
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            reveal(req_done);
            assert(rejected_id(c0, id));
            lemma_writes_none(added(o0, out@), 3);
            assert(self.ctrl@ + Seq::<u8>::empty() =~= self.ctrl@);
            assert(self.goaways@.take(self.goaways@.len() as int) =~= self.goaways@);
        }
    }

    /// `request_data_new` on the Budget API.
    pub(super) fn request_data_new_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_fr() * (data@.len() + 16) + 154 * (data@.len() + 16) + c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 4
                + request::c_req_new(),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            !old(self).req_known(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= c_fr() * (data@.len() + 16) + 154 * (data@.len() + 16) + c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 4
                + request::c_req_new(),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        let ghost n0 = bud.n();
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_added_refl(o0);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
        }
        if let Some(g) = self.goaway {
            if id >= g {
                self.request_reject_b(id, Ghost(data@), fin, out, Tracked(bud));
                return;
            }
        }
        proof {
            assert(!rejected_id(c0, id));
        }
        // `RequestStream::new`'s buffer, made at its final length and zero-filled (ruling R8): a constant.
        tick_req_new(Tracked(bud));
        let mut e = ReqEntry {
            id,
            stream: RequestStream::new(),
            rx_open: true,
            fin_seen: false,
            head: false,
            is_head: false,
            send_open: true,
            trailers: Vec::new(),
        };
        let ghost e0 = e;
        self.highest = match self.highest {
            Some(h) => if h < id {
                Some(id)
            } else {
                Some(h)
            },
            None => Some(id),
        };
        let pm = self.peer_max;
        let closing = feed_req_ok_b(&mut e, data, fin, pm, out, Tracked(bud));
        self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
        proof {
            assert(n0 - bud.n() <= request::c_req_new() + c_fr() * (data@.len() + 16));
            assert(2 * e.trailers@.len() <= 154 * (data@.len() + 16));
        }
        if closing {
            // `e` is dropped here (it has no box yet).
            req_frees_b(&e, Tracked(bud));
            self.closed = true;
            proof {
                lemma_new_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
            }
            return;
        }
        if !(e.fin_seen && !e.send_open) {
            let b = Box::new(e);
            let t = self.reqs.take();
            let (lo, _none, hi) = req_take_w_b(t, id, Tracked(bud));
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                lemma_map_absent(m0, id);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            tick(Tracked(bud), 1);
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                lemma_map_put(m0, id, b);
            }
        } else {
            // `e` is dropped here (it has no box).
            req_frees_b(&e, Tracked(bud));
            proof {
                lemma_req_del(m0, c0.rhist@, self.rhist@, c0.rstate@, id);
                lemma_map_absent(m0, id);
                lemma_map_absent(c0.rstate@, id);
            }
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_new_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
        }
    }

    /// `uni_data` on the Budget API.
    #[verifier::spinoff_prover]
    pub(super) fn uni_data_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_ud() * (data@.len() + 16) + uni::c_uni_frame() * old(self).buffered_of(id) + old(self).buffered_of(id)
                + c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + c_uopen(),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 2,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
        ensures
            uni_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= c_ud() * (data@.len() + 16) + uni::c_uni_frame() * old(self).buffered_of(id) + old(self).buffered_of(id)
                + c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + c_uopen(),
    {
        hide(uni::fed);
        let ghost c0 = *self;
        let ghost m0 = tv(self.unis);
        let ghost h = ht(self.unis);
        let ghost n0 = bud.n();
        let ghost d = data@.len();
        let ghost b = c0.buffered_of(id);
        let ghost cu = c_uopen();
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_uni_get(m0, c0.uhist@, c0.uset@, id);
            assert(c_join() == 6 && c_join2() == 13);
            lemma_uni_plan(d, b, h, cu);
        }
        let t = self.unis.take();
        let (lo, got, hi) = uni_take_w_b(t, id, Tracked(bud));
        let mut e = match got {
            // The entry's box is freed here.
            Some(b) => *b,
            None => UniEntry { id, stream: UniStream::new() },
        };
        let ghost e_old = e;
        proof {
            assert(b == e_old.stream.buffered());
        }
        // The box freed.
        tick(Tracked(bud), 1);
        let cap = data.len() / 3 + 1;
        let mut evs = uni_evs_b(data.len(), Tracked(bud));
        let ghost ev0 = evs;
        proof {
            lemma_x_ucall(d, b);
        }
        let r = e.stream.on_data_b(data, fin, &mut self.seen, &mut evs, Tracked(bud));
        self.uhist = Ghost(self.uhist@.insert(id, uni_hist_of(e)));
        let ghost n1 = bud.n();
        proof {
            lemma_fed_facts(e_old.stream, e.stream, data@, fin, c0.seen, self.seen, ev0, evs, r, 0);
            evs.lemma_wf();
            lemma_uni_tail(d, b, h, cu, evs@.len(), uni::ev_pairs(uni::views(evs@)));
        }
        match r {
            Err(c) => {
                // Put back, so the table's two halves are not dropped here.
                let j = uni_put_w_b(lo, Box::new(e), hi, Ghost(h), Tracked(bud));
                self.unis = j;
                self.close(c, out);
                // The new box, and the close's output.
                tick(Tracked(bud), 2);
            },
            Ok(()) => {
                self.apply_settings_b(&evs, Tracked(bud));
                self.uni_store_b(e, lo, hi, fin, Ghost(m0), Ghost(c0.uhist@), Ghost(h), Tracked(bud));
            },
        }
        // `evs` is dropped here: its buffer, each event's, and a visit per slot. Then a stream's `UniStream::new`
        // buffer, made at its final length and zero-filled (ruling R8), charged whether or not this call opened one: an
        // upper bound, and it keeps the branch out of this fn's context.
        tick_buf_drop_uni_new(evs.len(), cap, Tracked(bud));
        proof {
            lemma_uni_done(c0, *self, *old(out), *out, id, data@, fin, e_old, e, ev0, evs, r, 0);
        }
    }

    /// `uni_store` on the Budget API.
    pub(super) fn uni_store_b(
        &mut self,
        e: UniEntry,
        lo: Tree<Box<UniEntry>>,
        hi: Tree<Box<UniEntry>>,
        fin: bool,
        Ghost(m0): Ghost<Map<u64, Box<UniEntry>>>,
        Ghost(h0): Ghost<Map<u64, UHist>>,
        Ghost(h): Ghost<nat>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(bud).n() >= c_join2() * (h + 1) + 2,
            tbl(lo, 2),
            tbl(hi, 2),
            keys_lt(lo, e.id),
            keys_gt(hi, e.id),
            e.id % 4 == 2,
            ht(lo) <= h,
            ht(hi) <= h,
            tv(lo).union_prefer_right(tv(hi)) == m0.remove(e.id),
            unis_ok(m0, h0),
            uni_dom(m0, old(self).uset@),
            old(self).uhist@ == h0.insert(e.id, uni_hist_of(e)),
            !fin ==> e.stream.wf() && !e.stream.done(),
            tbl(old(self).reqs, 0),
            reqs_ok(tv(old(self).reqs), old(self).rhist@),
            req_dom(tv(old(self).reqs), old(self).rstate@),
        ensures
            tables_ok(final(self).reqs, final(self).unis, final(self).rhist@, final(self).uhist@, final(self).rstate@, final(self).uset@),
            *final(self) == (LegacyH3Conn { unis: final(self).unis, uset: final(self).uset, ..*old(self) }),
            final(self).uset@ == (if fin {
                old(self).uset@.remove(e.id)
            } else {
                old(self).uset@.insert(e.id)
            }),
            old(bud).n() - final(bud).n() <= c_join2() * (h + 1) + 2,
    {
        let ghost id = e.id;
        proof {
            assert(c_join() == 6 && c_join2() == 13);
        }
        if !fin {
            let b = Box::new(e);
            proof {
                lemma_uni_set(m0, h0, self.uset@, b);
            }
            let j = uni_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            tick(Tracked(bud), 1);
            self.unis = j;
            self.uset = Ghost(self.uset@.insert(id));
            proof {
                lemma_map_put(m0, id, b);
                lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            }
        } else {
            let ghost us0 = self.uset@;
            let j = tbl_join_b(lo, hi, Ghost(id), Ghost(2), Ghost(h), Tracked(bud));
            self.unis = j;
            self.uset = Ghost(self.uset@.remove(id));
            proof {
                lemma_uni_del(m0, h0, self.uhist@, us0, id);
                lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            }
            // `e` is dropped here: its queue's buffers.
            tick(Tracked(bud), 2);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-9
    //# Implementations MUST ignore unknown or unsupported values in all
    //# extensible protocol elements.
    /// `apply_settings` on the Budget API.
    pub(super) fn apply_settings_b(&mut self, evs: &CapVec<UniEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= 1 + evs@.len() + uni::ev_pairs(uni::views(evs@)),
            evs.wf(),
        ensures
            final(self).peer_max == events_fs(uni::views(evs@), old(self).peer_max),
            *final(self) == (LegacyH3Conn { peer_max: final(self).peer_max, ..*old(self) }),
            old(bud).n() - final(bud).n() <= 1 + evs@.len() + uni::ev_pairs(uni::views(evs@)),
    {
        let ghost ev = uni::views(evs@);
        let ghost b0 = bud.n();
        tick(Tracked(bud), 1);
        let mut k: usize = 0;
        proof {
            assert(ev.take(0) =~= Seq::<SpecUniEvent>::empty());
        }
        while k < evs.len()
            invariant
                evs.wf(),
                k <= evs@.len(),
                ev == uni::views(evs@),
                *self == (LegacyH3Conn { peer_max: self.peer_max, ..*old(self) }),
                self.peer_max == events_fs(ev.take(k as int), old(self).peer_max),
                b0 == old(bud).n(),
                b0 >= 1 + evs@.len() + uni::ev_pairs(ev),
                b0 - bud.n() <= 1 + k + uni::ev_pairs(ev.take(k as int)),
            decreases evs@.len() - k,
        {
            let ghost before = self.peer_max;
            proof {
                assert(ev.take(k + 1).drop_last() =~= ev.take(k as int));
                assert(ev.take(k + 1).last() == evs@[k as int]@);
                lemma_ev_pairs_take(ev, k + 1);
            }
            tick(Tracked(bud), 1);
            let ghost w0 = b0 - bud.n();
            if let UniEvent::PeerSettings(v) = evs.index(k) {
                let mut j: usize = 0;
                proof {
                    assert(v@.take(0) =~= Seq::<(u64, u64)>::empty());
                }
                while j < v.len()
                    invariant
                        j <= v@.len(),
                        *self == (LegacyH3Conn { peer_max: self.peer_max, ..*old(self) }),
                        self.peer_max == pairs_fs(v@.take(j as int), before),
                        b0 >= w0 + v@.len(),
                        b0 - bud.n() == w0 + j,
                    decreases v@.len() - j,
                {
                    tick(Tracked(bud), 1);
                    let (s, x) = v[j];
                    proof {
                        assert(v@.take(j + 1).drop_last() =~= v@.take(j as int));
                        assert(v@.take(j + 1).last() == v@[j as int]);
                    }
                    if s == SETTINGS_MAX_FIELD_SECTION_SIZE {
                        self.peer_max = Some(x);
                    }
                    j += 1;
                }
                proof {
                    assert(v@.take(v@.len() as int) =~= v@);
                }
            }
            k += 1;
        }
        proof {
            assert(ev.take(evs@.len() as int) =~= ev);
        }
    }

    /// `end_send` on the Budget API.
    pub(super) fn end_send_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + held_fields(*old(self), id),
            old(self).wf(),
            !old(self).closed,
            old(self).req_known(id),
        ensures
            final(self).wf(),
            *final(self) == (LegacyH3Conn { reqs: final(self).reqs, rstate: final(self).rstate, ..*old(self) }),
            frame(*old(self), *final(self), Some(id)),
            !final(self).req_respondable(id),
            final(self).req_receiving(id) == old(self).req_receiving(id),
            final(self).req_known(id) ==> final(self).req_state(id) == Some(
                ReqState { send_open: false, ..old(self).req_state(id)->0 },
            ),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 4 + removed_fields(*old(self), *final(self), id),
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join() == 6 && c_join2() == 13);
        }
        let t = self.reqs.take();
        let (lo, got, hi) = req_take_w_b(t, id, Tracked(bud));
        // The entry's box is freed here.
        let mut e = *got.unwrap();
        tick(Tracked(bud), 1);
        e.send_open = false;
        if !e.fin_seen {
            let b = Box::new(e);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                assert(c0.rhist@.insert(id, req_hist_of(e)) =~= c0.rhist@);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            tick(Tracked(bud), 1);
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                lemma_map_put(m0, id, b);
            }
        } else {
            let j = tbl_join_b(lo, hi, Ghost(id), Ghost(0), Ghost(h), Tracked(bud));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.remove(id));
            proof {
                lemma_req_del(m0, c0.rhist@, c0.rhist@, c0.rstate@, id);
                assert(removed_fields(c0, *self, id) == 2 * e.trailers@.len());
            }
            // `e` is dropped here.
            req_frees_b(&e, Tracked(bud));
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
        }
    }

    /// `on_stream_reset_ensures` with the budget's drop `spent` in place of the returned cost.
    pub open spec fn on_stream_reset_ensures_b(old: LegacyH3Conn, new: LegacyH3Conn, stream_id: u64, _code: u64, old_out: CapVec<Output>, new_out: CapVec<Output>, spent: int) -> bool {
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new_out@.len() <= old_out@.len() + MAX_OUTS
        &&& step(old, new, old_out@, new_out@)
        &&& new.goaways() == old.goaways()
        &&& frame(old, new, Some(stream_id))
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && stream_id % 4 == 2 && old.uni_known(stream_id) && critical(
            uni::kind_of_bytes(old.uni_hist(stream_id).0),
        ) ==> added(old_out@, new_out@) == seq![
            SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
        ]
        &&& !old.closed() && stream_id % 4 == 2 && !(old.uni_known(stream_id) && critical(
            uni::kind_of_bytes(old.uni_hist(stream_id).0),
        )) ==> added(old_out@, new_out@) == Seq::<SpecOutput>::empty() && !new.closed()
            && !new.uni_known(stream_id)
        &&& !old.closed() && stream_id % 4 == 0 ==> added(old_out@, new_out@) == reset_outs(
            stream_id,
            old.req_state(stream_id),
        ) && !new.closed() && !new.req_known(stream_id)
        &&& !old.closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
            old_out@,
            new_out@,
        ) == Seq::<SpecOutput>::empty() && !new.closed()
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
        // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
        &&& spent <= c_in() + c_map() * (ht_of(old, stream_id) + 1) + c_free() * removed_fields(
            old,
            new,
            stream_id,
        )
    }

    /// `on_stream_reset` on the Budget API. Its requires reads `held_fields` where the ensures reads `removed_fields`.
    pub fn on_stream_reset_b(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * held_fields(*old(self), stream_id),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            Self::on_stream_reset_ensures_b(*old(self), *final(self), stream_id, _code, *old(out), *final(out), old(bud).n() - final(bud).n()),
    {
        self.on_stream_reset_body_b(stream_id, _code, out, Tracked(bud))
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
    //# If either control
    //# stream is closed at any point, this MUST be treated as a connection
    //# error of type H3_CLOSED_CRITICAL_STREAM.
    //= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
    //# Closure of either unidirectional stream type MUST be treated as a
    //# connection error of type H3_CLOSED_CRITICAL_STREAM.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
    //# A receiver MUST tolerate unidirectional streams being
    //# closed or reset prior to the reception of the unidirectional stream
    //# header.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-8
    //# Because new error codes can be defined without negotiation (see
    //# Section 9), use of an error code in an unexpected context or receipt
    //# of an unknown error code MUST be treated as equivalent to
    //# H3_NO_ERROR.
    //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
    //# If a client-initiated
    //# stream terminates without enough of the HTTP message to provide a
    //# complete response, the server SHOULD abort its response stream with
    //# the error code H3_REQUEST_INCOMPLETE.
    /// `on_stream_reset_body` on the Budget API.
    fn on_stream_reset_body_b(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * held_fields(*old(self), stream_id),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + MAX_OUTS,
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).goaways() == old(self).goaways(),
            frame(*old(self), *final(self), Some(stream_id)),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() && stream_id % 4 == 2 && old(self).uni_known(stream_id) && critical(
                uni::kind_of_bytes(old(self).uni_hist(stream_id).0),
            ) ==> added(old(out)@, final(out)@) == seq![
                SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
            ],
            !old(self).closed() && stream_id % 4 == 2 && !(old(self).uni_known(stream_id) && critical(
                uni::kind_of_bytes(old(self).uni_hist(stream_id).0),
            )) ==> added(old(out)@, final(out)@) == Seq::<SpecOutput>::empty() && !final(self).closed()
                && !final(self).uni_known(stream_id),
            !old(self).closed() && stream_id % 4 == 0 ==> added(old(out)@, final(out)@) == reset_outs(
                stream_id,
                old(self).req_state(stream_id),
            ) && !final(self).closed() && !final(self).req_known(stream_id),
            !old(self).closed() && stream_id % 4 != 0 && stream_id % 4 != 2 ==> added(
                old(out)@,
                final(out)@,
            ) == Seq::<SpecOutput>::empty() && !final(self).closed(),
            final(self).highest_accepted() == old(self).highest_accepted(),
            final(self).uni_seen() == old(self).uni_seen(),
            // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
            old(bud).n() - final(bud).n() <= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * removed_fields(
                *old(self),
                *final(self),
                stream_id,
            ),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        proof {
            lemma_added_refl(o0);
        }
        if self.closed {
            proof {
                Self::lemma_idle(*self, out@);
            }
            return;
        }
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            assert(c_get() == 1 && c_free() == 1 && c_join() == 6 && c_join2() == 13);
        }
        if stream_id % 4 == 2 {
            let ghost m0 = tv(self.unis);
            let ghost h = ht(self.unis);
            let g = tbl_get_b(&self.unis, stream_id, Tracked(bud));
            proof {
                lemma_uni_get(m0, c0.uhist@, c0.uset@, stream_id);
            }
            let k = match g {
                Some(e) => Some(e.stream.kind()),
                None => None,
            };
            match k {
                Some(UniKind::Control) | Some(UniKind::QpackEncoder) | Some(UniKind::QpackDecoder) => {
                    self.close(H3_CLOSED_CRITICAL_STREAM, out);
                    // The close's output.
                    tick(Tracked(bud), 1);
                    return;
                },
                Some(_) => {
                    self.reset_uni_b(stream_id, Tracked(bud));
                },
                None => {},
            }
        } else if stream_id % 4 == 0 {
            self.reset_req_b(stream_id, out, Tracked(bud));
        }
        proof {
            if added(o0, out@).len() == 0 {
                Self::lemma_idle(c0, o0);
            }
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
        }
    }

    /// `reset_uni` on the Budget API.
    pub(super) fn reset_uni_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + 3,
            old(self).wf(),
            !old(self).closed,
            id % 4 == 2,
            old(self).uset@.contains(id),
        ensures
            final(self).wf(),
            *final(self) == (LegacyH3Conn { unis: final(self).unis, uset: final(self).uset, ..*old(self) }),
            final(self).uset@ == old(self).uset@.remove(id),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + 3,
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.unis);
        let ghost h = ht(self.unis);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_uni_get(m0, c0.uhist@, c0.uset@, id);
            assert(c_join2() == 13);
        }
        let t = self.unis.take();
        let (lo, _e, hi) = uni_take_w_b(t, id, Tracked(bud));
        let j = tbl_join_b(lo, hi, Ghost(id), Ghost(2), Ghost(h), Tracked(bud));
        self.unis = j;
        self.uset = Ghost(self.uset@.remove(id));
        proof {
            lemma_uni_del(m0, c0.uhist@, c0.uhist@, c0.uset@, id);
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
        }
        // The entry is dropped here: its box and its queue's buffers.
        tick(Tracked(bud), 3);
    }

    /// `reset_req` on the Budget API.
    pub(super) fn reset_req_b(&mut self, id: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 5 + held_fields(*old(self), id),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
        ensures
            final(self).wf(),
            *final(self) == (LegacyH3Conn { reqs: final(self).reqs, rstate: final(self).rstate, ..*old(self) }),
            final(self).rstate@ == old(self).rstate@.remove(id),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + 1,
            extends(old(out)@, final(out)@),
            added(old(out)@, final(out)@) == reset_outs(id, old(self).req_state(id)),
            outs_ok(added(old(out)@, final(out)@), false),
            writes_on(added(old(out)@, final(out)@), 3) == Seq::<u8>::empty(),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + 5 + removed_fields(
                *old(self),
                *final(self),
                id,
            ),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_added_refl(o0);
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            assert(c_join2() == 13);
        }
        let t = self.reqs.take();
        let (lo, got, hi) = req_take_w_b(t, id, Tracked(bud));
        let j = tbl_join_b(lo, hi, Ghost(id), Ghost(0), Ghost(h), Tracked(bud));
        self.reqs = j;
        proof {
            lemma_map_absent(m0, id);
            lemma_map_absent(c0.rstate@, id);
        }
        if let Some(b) = got {
            let e = *b;
            proof {
                lemma_req_del(m0, c0.rhist@, c0.rhist@, c0.rstate@, id);
            }
            self.rstate = Ghost(self.rstate@.remove(id));
            if e.send_open {
                let code = if e.fin_seen {
                    H3_REQUEST_CANCELLED
                } else {
                    H3_REQUEST_INCOMPLETE
                };
                let w = Output::ResetStream { stream_id: id, code };
                out.push(w);
                // The output.
                tick(Tracked(bud), 1);
                proof {
                    lemma_added_push(o0, o0, w);
                    assert(added(o0, out@) =~= seq![w@]);
                    lemma_writes_one(w@, 3);
                }
            }
            proof {
                assert(removed_fields(c0, *self, id) == 2 * e.trailers@.len());
            }
            // `e` is dropped here, and its box above.
            tick(Tracked(bud), 1);
            req_frees_b(&e, Tracked(bud));
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            assert(writes_on(Seq::<SpecOutput>::empty(), 3) == Seq::<u8>::empty());
        }
    }

    /// `on_stop_sending_ensures` with the budget's drop `spent` in place of the returned cost.
    pub open spec fn on_stop_sending_ensures_b(old: LegacyH3Conn, new: LegacyH3Conn, stream_id: u64, _code: u64, old_out: CapVec<Output>, new_out: CapVec<Output>, spent: int) -> bool {
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new_out@.len() <= old_out@.len() + MAX_OUTS
        &&& step(old, new, old_out@, new_out@)
        &&& new.goaways() == old.goaways()
        &&& frame(old, new, Some(stream_id))
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& !old.closed() && stream_id == 3 ==> added(old_out@, new_out@) == seq![
            SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
        ]
        &&& !old.closed() ==> !new.req_respondable(stream_id)
        &&& !old.closed() && stream_id != 3 ==> added(old_out@, new_out@) == Seq::<
            SpecOutput,
        >::empty() && !new.closed() && new.req_receiving(stream_id) == old.req_receiving(stream_id) && (new.req_known(stream_id) ==> old.req_known(
            stream_id,
        ) && new.req_state(stream_id) == Some(
            ReqState { send_open: false, ..old.req_state(stream_id)->0 },
        ))
        &&& new.req_hist(stream_id) == old.req_hist(stream_id)
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
        // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
        &&& spent <= c_in() + c_map() * (ht_of(old, stream_id) + 1) + c_free() * removed_fields(
            old,
            new,
            stream_id,
        )
    }

    /// `on_stop_sending` on the Budget API. Its requires reads `held_fields` where the ensures reads `removed_fields`.
    pub fn on_stop_sending_b(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * held_fields(*old(self), stream_id),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            Self::on_stop_sending_ensures_b(*old(self), *final(self), stream_id, _code, *old(out), *final(out), old(bud).n() - final(bud).n()),
    {
        self.on_stop_sending_body_b(stream_id, _code, out, Tracked(bud))
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
    //# The
    //# sender MUST NOT close the control stream, and the receiver MUST NOT
    //# request that the sender close the control stream.
    /// `on_stop_sending_body` on the Budget API.
    fn on_stop_sending_body_b(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * held_fields(*old(self), stream_id),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + MAX_OUTS,
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).goaways() == old(self).goaways(),
            frame(*old(self), *final(self), Some(stream_id)),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            !old(self).closed() && stream_id == 3 ==> added(old(out)@, final(out)@) == seq![
                SpecOutput::CloseConnection { code: H3_CLOSED_CRITICAL_STREAM },
            ],
            !old(self).closed() ==> !final(self).req_respondable(stream_id),
            !old(self).closed() && stream_id != 3 ==> added(old(out)@, final(out)@) == Seq::<
                SpecOutput,
            >::empty() && !final(self).closed() && final(self).req_receiving(stream_id) == old(
                self,
            ).req_receiving(stream_id) && (final(self).req_known(stream_id) ==> old(self).req_known(
                stream_id,
            ) && final(self).req_state(stream_id) == Some(
                ReqState { send_open: false, ..old(self).req_state(stream_id)->0 },
            )),
            final(self).req_hist(stream_id) == old(self).req_hist(stream_id),
            final(self).highest_accepted() == old(self).highest_accepted(),
            final(self).uni_seen() == old(self).uni_seen(),
            // `removed_fields` is not bounded by the call's input: N6, owned by carryover cat-C15-teardown (9b4).
            old(bud).n() - final(bud).n() <= c_in() + c_map() * (ht_of(*old(self), stream_id) + 1) + c_free() * removed_fields(
                *old(self),
                *final(self),
                stream_id,
            ),
    {
        let ghost c0 = *self;
        if self.closed {
            proof {
                Self::lemma_idle(*self, out@);
            }
            return;
        }
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, stream_id);
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, 3);
            assert(c_get() == 1 && c_free() == 1);
        }
        if stream_id == 3 {
            self.close(H3_CLOSED_CRITICAL_STREAM, out);
            // The close's output.
            tick(Tracked(bud), 1);
            return;
        }
        if stream_id % 4 != 0 {
            // No request stream: request keys are 0 mod 4 (`tbl(reqs, 0)`).
            proof {
                Self::lemma_idle(*self, out@);
            }
            return;
        }
        let g = tbl_get_b(&self.reqs, stream_id, Tracked(bud));
        let known = g.is_some();
        if known {
            self.end_send_b(stream_id, Tracked(bud));
        }
        proof {
            Self::lemma_idle(*self, out@);
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
        }
    }
}

/// Charges a dropped request entry's buffers beside its box (`req_frees`): two ticks per trailer line, so no sum
/// overflows.
pub(super) fn req_frees_b(e: &ReqEntry, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= req_frees(*e),
    ensures
        old(bud).n() - final(bud).n() == req_frees(*e),
{
    tick(Tracked(bud), 3);
    let n = e.trailers.len() as u64;
    if n > 0 {
        tick(Tracked(bud), n);
        tick(Tracked(bud), n);
    }
}

/// Charges `RequestStream::new`'s buffer, made at its final length and zero-filled (ruling R8): `request::c_req_new()`.
pub(super) fn tick_req_new(Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= request::c_req_new(),
    ensures
        old(bud).n() - final(bud).n() == request::c_req_new(),
{
    tick(Tracked(bud), 2 * (request::REQ_BUF_CAP as u64) + 1);
}

/// Charges `UniStream::new`'s buffer, made at its final length and zero-filled (ruling R8): `c_uopen()`.
pub(super) fn tick_uni_new(Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= c_uopen(),
    ensures
        old(bud).n() - final(bud).n() == c_uopen(),
{
    proof {
        reveal(c_uopen);
    }
    tick(Tracked(bud), 2 * (uni::UNI_BUF_CAP as u64) + 1);
}

/// `uni_data_b`'s event buffer for `n` bytes, made at its final length (`n / 3 + 1` slots): its allocation and slot
/// writes.
pub(super) fn uni_evs_b(n: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: CapVec<UniEvent>)
    requires
        old(bud).n() >= x_evs(n as nat),
    ensures
        r.wf(),
        r@ == Seq::<UniEvent>::empty(),
        r.cap() == n / 3 + 1,
        old(bud).n() - final(bud).n() == x_evs(n as nat),
{
    proof {
        reveal(x_evs);
    }
    let cap = n / 3 + 1;
    tick(Tracked(bud), 1);
    tick(Tracked(bud), cap as u64);
    CapVec::new(cap)
}

/// `uni_evs_b`'s charge: the event buffer's allocation and its `d / 3 + 1` slot writes. Opaque, so `uni_data_b`'s
/// context holds one term for it.
#[verifier::opaque]
pub(super) open spec fn x_evs(d: nat) -> nat {
    1 + (d / 3 + 1)
}

/// `UniStream::on_data_b`'s bound. Opaque, so `uni_data_b`'s context holds one term for it until the call
/// (`lemma_x_ucall`).
#[verifier::opaque]
pub(super) open spec fn x_ucall(d: nat, b: nat) -> nat {
    uni::c_uni() * (d + 16) + uni::c_uni_frame() * b
}

pub(super) proof fn lemma_x_ucall(d: nat, b: nat)
    ensures
        x_ucall(d, b) == uni::c_uni() * (d + 16) + uni::c_uni_frame() * b,
{
    reveal(x_ucall);
}

/// What `uni_data_b` keeps for after the stream's call (`lemma_uni_tail`): either branch, the event buffer's drop and
/// `cu` (`c_uopen()`). Opaque, so `uni_data_b`'s context holds one term for it.
#[verifier::opaque]
pub(super) open spec fn x_utail(d: nat, b: nat, h: nat, cu: nat) -> nat {
    3 * (d / 3 + 1) + d + b + c_join2() * (h + 1) + 4 + cu
}

/// `uni_data`'s bound covers the take, the box's free, the event buffer, `UniStream::on_data_b` and what is kept for
/// after them.
pub(super) proof fn lemma_uni_plan(d: nat, b: nat, h: nat, cu: nat)
    ensures
        c_take() * (h + 1) + 1 + x_evs(d) + x_ucall(d, b) + x_utail(d, b, h, cu) <= c_ud() * (d + 16) + uni::c_uni_frame() * b + b
            + c_take() * (h + 1) + c_join2() * (h + 1) + cu,
{
    reveal(x_evs);
    reveal(x_ucall);
    reveal(x_utail);
}

/// What `uni_data_b` kept covers either branch (the put and the close's output, or the settings of the `nev` events and
/// `uni_store_b`), then the event buffer's drop and `cu`.
pub(super) proof fn lemma_uni_tail(d: nat, b: nat, h: nat, cu: nat, nev: nat, pairs: nat)
    requires
        nev <= d / 3 + 1,
        2 * pairs <= d + b,
    ensures
        (1 + nev + pairs) + c_join2() * (h + 1) + 2 + (1 + nev + (d / 3 + 1) + cu) <= x_utail(d, b, h, cu),
        c_join() * (h + 1) + 2 + (1 + nev + (d / 3 + 1) + cu) <= x_utail(d, b, h, cu),
{
    reveal(x_utail);
}

/// Charges a dropped event buffer of `cap` slots holding `n` events: its free, each event's, and a visit per slot.
pub(super) fn tick_buf_drop(n: usize, cap: usize, Tracked(bud): Tracked<&mut Budget>)
    requires
        1 <= cap,
        old(bud).n() >= 1 + n + cap,
    ensures
        old(bud).n() - final(bud).n() == 1 + n + cap,
{
    tick(Tracked(bud), 1);
    if n > 0 {
        tick(Tracked(bud), n as u64);
    }
    tick(Tracked(bud), cap as u64);
}

/// `tick_buf_drop`, then `tick_uni_new`: `uni_data_b`'s charges after its branch, in one call.
pub(super) fn tick_buf_drop_uni_new(n: usize, cap: usize, Tracked(bud): Tracked<&mut Budget>)
    requires
        1 <= cap,
        old(bud).n() >= 1 + n + cap + c_uopen(),
    ensures
        old(bud).n() - final(bud).n() == 1 + n + cap + c_uopen(),
{
    tick_buf_drop(n, cap, Tracked(bud));
    tick_uni_new(Tracked(bud));
}

/// A prefix of uni events carries at most the SETTINGS pairs all of them do.
pub(super) proof fn lemma_ev_pairs_take(s: Seq<SpecUniEvent>, j: int)
    requires
        0 <= j <= s.len(),
    ensures
        uni::ev_pairs(s.take(j)) <= uni::ev_pairs(s),
    decreases s.len(),
{
    if j < s.len() {
        lemma_ev_pairs_take(s.drop_last(), j);
        assert(s.drop_last().take(j) =~= s.take(j));
    } else {
        assert(s.take(j) =~= s);
    }
}

} // verus!
