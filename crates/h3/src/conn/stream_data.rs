//! Input calls: stream data, reset and STOP_SENDING, each O(d + log n) (rule 7): the stream's table lookup, take and
//! put or join (`c_map()` per level), its machine's call (O(d)), and constants: an entry's machine and trailer section
//! are dropped in O(1) (`c_req_drop`, `UniTok::discard`).
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use byteq::budget::{tick, Budget};

verus! {

// =============================================================================
// Costs
// =============================================================================

/// An input call's cost per byte (`H3Api`'s `c_h3_byte()`).
pub open spec fn c_in_byte() -> nat {
    0x100
}

/// An input call's constant beside its table levels: `H3Api`'s `c_h3_unit()` less the output buffer.
pub open spec fn c_in_call() -> nat {
    0x3000
}

/// An input call on `d` bytes over a table of height `h`.
pub open spec fn x_in(d: nat, h: nat) -> nat {
    c_in_byte() * d + c_in_call() + c_map() * (h + 1)
}

/// A request-stream path's constant beside the machine's per-byte cost and the take and put or join: the machine's
/// call constant, `deliver_b`, the error's outputs, a dropped entry, the boxes.
pub(super) open spec fn c_rqk() -> nat {
    0x2800
}

/// A request-stream path on `d` bytes over a table of height `h`, the lookup aside.
pub(super) open spec fn x_rq(d: nat, h: nat) -> nat {
    req_stream::c_rq_byte() * d + c_rqk() + c_take() * (h + 1) + c_join2() * (h + 1)
}

/// A uni-stream path's constant beside the machine's per-byte cost and the take and put or join: the machine's call
/// constant, a new stream, a dropped one, the event buffer's allocation and drop, the close's output, the boxes.
pub(super) open spec fn c_unk() -> nat {
    0x400
}

/// A uni-stream path on `d` bytes over a table of height `h`: the machine's, one more per byte (the event buffer, at
/// most `d / 2 + 1` slots, and the settings applied per event), and the take and put or join.
pub(super) open spec fn x_un(d: nat, h: nat) -> nat {
    uni_tok::c_uni() * (d + 1) + d + c_unk() + c_take() * (h + 1) + c_join2() * (h + 1)
}

/// The cost constants' values.
pub(super) proof fn lemma_in_consts()
    ensures
        req_stream::c_rq_byte() == 0xA2,
        req_stream::c_rq_call() == 0x1A01,
        req_stream::c_hd_drop() == 0x400,
        c_section_drop() == 132,
        c_req_drop() == 0x400 + 262,
        uni_tok::c_uni() == 250,
        uni_tok::c_uni_k() == 136,
        uni_tok::c_uni_new() == 100,
        uni_tok::c_uni_drop() == 514,
        c_get() == 1,
        c_take() == 44,
        c_join() == 6,
        c_join2() == 13,
        c_map() == 58,
{
}

/// A unidirectional stream's call on `n` bytes asks for at most: its events' list, the stream's queues and its identifiers' nodes,
/// and its entry put back.
pub open spec fn m_uni(n: nat) -> nat {
    16 * (n / 2 + 1) + uni_tok::uni_bytes_max() + m_put_box()
}

/// The events' list, `c` slots.
proof fn lemma_uni_evs(c: nat)
    ensures
        sized() ==> c * slot_bytes::<UniTokEvent>() <= 16 * c,
{
    if sized() {
        lemma_sized();
        let s = slot_bytes::<UniTokEvent>();
        assert(c * s <= 16 * c) by (nonlinear_arith)
            requires
                s <= 16,
        ;
    }
}

/// The request path fits an input call: the lookup, then `x_rq`.
pub(super) proof fn lemma_rq_in(d: nat, h: nat)
    ensures
        c_get() * (h + 1) + 1 + x_rq(d, h) <= x_in(d, h),
{
    lemma_in_consts();
    let h1 = h + 1;
    assert(c_get() * h1 + c_take() * h1 + c_join2() * h1 == c_map() * h1) by (nonlinear_arith)
        requires
            c_get() == 1,
            c_take() == 44,
            c_join2() == 13,
            c_map() == 58,
    ;
    assert(req_stream::c_rq_byte() * d <= c_in_byte() * d) by (nonlinear_arith)
        requires
            req_stream::c_rq_byte() == 0xA2,
            c_in_byte() == 0x100,
    ;
}

/// The uni path fits an input call: `x_un`.
pub(super) proof fn lemma_un_in(d: nat, h: nat)
    ensures
        x_un(d, h) <= x_in(d, h),
{
    lemma_in_consts();
    let h1 = h + 1;
    assert(c_take() * h1 + c_join2() * h1 <= c_map() * h1) by (nonlinear_arith)
        requires
            c_take() == 44,
            c_join2() == 13,
            c_map() == 58,
    ;
    assert(uni_tok::c_uni() * (d + 1) + d <= c_in_byte() * d + 250) by (nonlinear_arith)
        requires
            uni_tok::c_uni() == 250,
            c_in_byte() == 0x100,
    ;
}

impl H3Conn {
    /// `on_stream_data`'s ensures, with the budget's drop `spent`.
    pub open spec fn on_stream_data_ensures_b(old: H3Conn, new: H3Conn, stream_id: u64, data: &[u8], fin: bool, old_out: CapVec<Output>, new_out: CapVec<Output>, spent: int) -> bool {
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
        // Ruling H34F-R16: a request stream is dropped only once its FIN was seen (now or before).
        &&& !old.closed() && stream_id % 4 == 0 && !new.req_known(stream_id) && !new.closed()
            ==> fin || (old.req_known(stream_id) && old.req_state(stream_id)->0.fin_seen)
        &&& spent <= x_in(data@.len() as nat, ht_of(old, stream_id))
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-8.1
    //# H3_STREAM_CREATION_ERROR (0x0103):  The endpoint detected that its
    //# peer created a stream that it will not accept.
    /// Data on stream `stream_id` (then its FIN when `fin`). A stream the connection does not track yet fits under the
    /// transport's stream credit (ruling G1).
    pub fn on_stream_data_b(&mut self, stream_id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= x_in(data@.len() as nat, ht_of(*old(self), stream_id)),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
            stream_id % 4 == 0 && !old(self).req_known(stream_id) ==> old(self).req_count() < H3_MAX_PEER_STREAMS,
            stream_id % 4 == 2 && !old(self).uni_known(stream_id) ==> old(self).uni_count() < H3_MAX_PEER_UNI,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + MAX_OUTS * 296 <= old(bud).asked() + m_h3_data(data@.len() as nat),
            Self::on_stream_data_ensures_b(*old(self), *final(self), stream_id, data, fin, *old(out), *final(out), old(bud).n() - final(bud).n()),
    {
        let ghost c0 = *self;
        let ghost d = data@.len() as nat;
        if self.closed {
            proof {
                Self::lemma_idle(*self, out@);
            }
            return;
        }
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            reveal(req_dom);
            reveal(uni_dom);
            lemma_tv_len(c0.reqs);
            lemma_tv_len(c0.unis);
        }
        if stream_id % 4 == 0 {
            proof {
                lemma_rq_in(d, ht(c0.reqs));
            }
            self.request_data_b(stream_id, data, fin, out, Tracked(bud));
            proof {
                reveal(req_done);
            }
        } else if stream_id % 4 == 2 {
            proof {
                lemma_un_in(d, ht(c0.unis));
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

    /// Data on request stream `id`: dispatched on its state.
    pub(super) fn request_data_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_get() * (ht(old(self).reqs) + 1) + 1 + x_rq(data@.len() as nat, ht(old(self).reqs)),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
            !old(self).req_known(id) ==> seq(old(self).reqs).len() < H3_MAX_PEER_STREAMS,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box() + m_feed(data@.len() as nat),
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= c_get() * (ht(old(self).reqs) + 1) + 1 + x_rq(data@.len() as nat, ht(old(self).reqs)),
    {
        proof {
            lemma_tbl_sizes();
        }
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

    /// Data on a request stream no longer received: nothing output; its FIN forgets it once our sending part is done.
    // `out` is in the ensures only: nothing is output.
    #[allow(unused_variables)]
    pub(super) fn request_idle_b(&mut self, id: u64, Ghost(data): Ghost<Seq<u8>>, fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(self).req_known(id),
            !old(self).req_receiving(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            req_done(*old(self), *final(self), *old(out), *final(out), id, data, fin),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
    {
        proof {
            lemma_tbl_sizes();
        }
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            reveal(req_done);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            lemma_in_consts();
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
            let ghost ask0 = *bud;
            tick(Tracked(bud), 1);
            proof {
                lemma_ask_sizes();
                Budget::ask(bud, REQ_BOX_BYTES as nat);
                lemma_owed_up(ask0, *bud, 1, REQ_BOX_BYTES as nat);
            }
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
            }
            drop_req_b(e, Tracked(bud));
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            Self::lemma_idle(*self, out@);
            lemma_added_refl(out@);
            assert(added(out@, out@) == Seq::<SpecOutput>::empty());
        }
    }

    /// Data on a request stream still received: its machine fed (`feed_req_b`), the entry kept, or dropped once the
    /// request has ended both ways.
    pub(super) fn request_feed_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= x_rq(data@.len() as nat, ht(old(self).reqs)),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(self).req_receiving(id),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box() + m_feed(data@.len() as nat),
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= x_rq(data@.len() as nat, ht(old(self).reqs)),
    {
        proof {
            lemma_tbl_sizes();
        }
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            lemma_in_consts();
        }
        let t = self.reqs.take();
        let (lo, got, hi) = req_take_w_b(t, id, Tracked(bud));
        // The entry's box is freed here.
        let mut e = *got.unwrap();
        tick(Tracked(bud), 1);
        let ghost e0 = e;
        proof {
            assert(e0 == *m0[id]);
        }
        let pm = self.peer_max;
        let closing = feed_req_b(&mut e, data, fin, pm, out, Tracked(bud));
        self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
        if !(e.fin_seen && !e.send_open) {
            // Kept (on a close too); an entry ended both ways is dropped, closing or not (`reqs_ok`).
            let b = Box::new(e);
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            let ghost ask0 = *bud;
            tick(Tracked(bud), 1);
            proof {
                lemma_ask_sizes();
                Budget::ask(bud, REQ_BOX_BYTES as nat);
                lemma_owed_up(ask0, *bud, 1, REQ_BOX_BYTES as nat);
            }
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            self.closed = closing;
            proof {
                lemma_map_put(m0, id, b);
            }
        } else {
            let j = tbl_join_b(lo, hi, Ghost(id), Ghost(0), Ghost(h), Tracked(bud));
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.remove(id));
            self.closed = closing;
            proof {
                lemma_req_del(m0, c0.rhist@, self.rhist@, c0.rstate@, id);
            }
            drop_req_b(e, Tracked(bud));
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_feed_done(c0, *self, *old(out), *out, id, data@, fin, e0, e, closing);
        }
    }

    /// A new request stream at or above our GOAWAY's ID: rejected, never fed; kept, neither received nor answerable,
    /// until the peer's FIN or reset.
    pub(super) fn request_reject_b(&mut self, id: u64, Ghost(data): Ghost<Seq<u8>>, fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 3,
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            !old(self).req_known(id),
            rejected_id(*old(self), id),
            seq(old(self).reqs).len() < H3_MAX_PEER_STREAMS,
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            req_done(*old(self), *final(self), *old(out), *final(out), id, data, fin),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join() * (ht(old(self).reqs) + 1) + 3,
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_added_refl(o0);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            lemma_in_consts();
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
            // Kept until the peer's FIN or reset, so data in flight is ignored.
            let e = ReqEntry {
                id,
                stream: ReqStream::new(),
                rx_open: false,
                fin_seen: false,
                head: false,
                is_head: false,
                send_open: false,
                resp_open: false,
                no_content: false,
                trailers: None,
                ev: Ghost(Seq::empty()),
            };
            proof {
                assert(request::concat_bodies(Seq::<SpecReqEvent>::empty()) == Seq::<SpecReqEvent>::empty());
            }
            let b = Box::new(e);
            let t = self.reqs.take();
            let (lo, _none, hi) = req_take_w_b(t, id, Tracked(bud));
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                lemma_map_absent(m0, id);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            let ghost ask0 = *bud;
            tick(Tracked(bud), 1);
            proof {
                lemma_ask_sizes();
                Budget::ask(bud, REQ_BOX_BYTES as nat);
                lemma_owed_up(ask0, *bud, 1, REQ_BOX_BYTES as nat);
            }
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

    /// Data opening request stream `id`: rejected at or above our GOAWAY's ID, else accepted and fed.
    pub(super) fn request_data_new_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= x_rq(data@.len() as nat, ht(old(self).reqs)),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            !old(self).req_known(id),
            seq(old(self).reqs).len() < H3_MAX_PEER_STREAMS,
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box() + m_feed(data@.len() as nat),
            req_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= x_rq(data@.len() as nat, ht(old(self).reqs)),
    {
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_added_refl(o0);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            lemma_in_consts();
        }
        if let Some(g) = self.goaway {
            if id >= g {
                self.request_reject_b(id, Ghost(data@), fin, out, Tracked(bud));
                return;
            }
        }
        proof {
            assert(!rejected_id(c0, id));
            assert(request::concat_bodies(Seq::<SpecReqEvent>::empty()) == Seq::<SpecReqEvent>::empty());
        }
        let mut e = ReqEntry {
            id,
            stream: ReqStream::new(),
            rx_open: true,
            fin_seen: false,
            head: false,
            is_head: false,
            send_open: true,
            resp_open: false,
            no_content: false,
            trailers: None,
            ev: Ghost(Seq::empty()),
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
        let closing = feed_req_b(&mut e, data, fin, pm, out, Tracked(bud));
        self.rhist = Ghost(self.rhist@.insert(id, req_hist_of(e)));
        if !closing && !(e.fin_seen && !e.send_open) {
            let b = Box::new(e);
            let t = self.reqs.take();
            let (lo, _none, hi) = req_take_w_b(t, id, Tracked(bud));
            proof {
                lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
                lemma_map_absent(m0, id);
            }
            let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            let ghost ask0 = *bud;
            tick(Tracked(bud), 1);
            proof {
                lemma_ask_sizes();
                Budget::ask(bud, REQ_BOX_BYTES as nat);
                lemma_owed_up(ask0, *bud, 1, REQ_BOX_BYTES as nat);
            }
            self.reqs = j;
            self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
            proof {
                lemma_map_put(m0, id, b);
            }
        } else {
            // `e` is dropped here (it has no box): on a close, or a request ended both ways already.
            drop_req_b(e, Tracked(bud));
            self.closed = closing;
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

    /// Data on peer uni stream `id`: its machine (made at the stream's first data) fed; on its error the connection
    /// closes and the stream is dropped; else the settings applied, and the stream kept, or dropped at its FIN.
    #[verifier::spinoff_prover]
    pub(super) fn uni_data_b(&mut self, id: u64, data: &[u8], fin: bool, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= x_un(data@.len() as nat, ht(old(self).unis)),
            old(self).wf(),
            !old(self).closed,
            id % 4 == 2,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
            !old(self).uni_known(id) ==> seq(old(self).unis).len() < H3_MAX_PEER_UNI,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_uni(data@.len() as nat),
            uni_done(*old(self), *final(self), *old(out), *final(out), id, data@, fin),
            old(bud).n() - final(bud).n() <= x_un(data@.len() as nat, ht(old(self).unis)),
    {
        hide(uni_tok::fed);
        let ghost c0 = *self;
        let ghost m0 = tv(self.unis);
        let ghost h = ht(self.unis);
        let ghost n0 = bud.n();
        let ghost d = data@.len() as nat;
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_uni_get(m0, c0.uhist@, c0.uset@, id);
            lemma_in_consts();
        }
        let t = self.unis.take();
        let (lo, got, hi) = uni_take_w_b(t, id, Tracked(bud));
        let mut e = match got {
            Some(b) => {
                // The entry's box is freed here.
                tick(Tracked(bud), 1);
                *b
            },
            None => {
                // `UniTok::new`'s two token queues (ruling R8).
                let ghost ask0 = *bud;
                tick(Tracked(bud), 100);
                let stream = UniTok::new();
                proof {
                    Budget::ask(bud, stream.bytes());
                    lemma_owed_up(ask0, *bud, 1, stream.bytes());
                }
                UniEntry { id, stream }
            },
        };
        let ghost e_old = e;
        // The event buffer: at most one event per 2 bytes and one more; its allocation and slots (ruling R8).
        let cap = data.len() / 2 + 1;
        let ghost ask0 = *bud;
        tick(Tracked(bud), 1);
        tick(Tracked(bud), cap as u64);
        let mut evs: CapVec<UniTokEvent> = CapVec::new(cap);
        proof {
            lemma_ask_sizes();
            Budget::ask_slots(bud, ask0, cap as nat, slot_bytes::<UniTokEvent>());
            lemma_uni_evs(cap as nat);
        }
        let ghost ev0 = evs;
        proof {
            assert(n0 - bud.n() <= (c_take() * (h + 1)) + 100 + 1 + cap);
        }
        let r = e.stream.on_data_b(data, fin, &mut self.seen, &mut evs, Tracked(bud));
        self.uhist = Ghost(self.uhist@.insert(id, uni_hist_of(e)));
        proof {
            reveal(uni_tok::fed);
            assert(evs@.skip(0) =~= evs@);
            evs.lemma_wf();
        }
        proof {
            e.stream.lemma_mem();
        }
        self.uni_finish_b(e, lo, hi, &evs, r, fin, Ghost(m0), Ghost(c0.uhist@), Ghost(h), out, Tracked(bud));
        // `evs` is dropped here: its buffer (its events hold none).
        tick(Tracked(bud), 1);
        proof {
            lemma_uni_done(c0, *self, *old(out), *out, id, data@, fin, e_old, e, ev0, evs, r, 0);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-8
    //# Similar to stream errors, an HTTP/3 implementation can terminate a
    //# QUIC connection and communicate the reason using an error code from
    //# Section 8.1.
    /// `uni_data_b` after the machine's call: on its error the stream is dropped and the connection closes; else the
    /// settings are applied and the stream kept, or dropped at its FIN.
    pub(super) fn uni_finish_b(
        &mut self,
        e: UniEntry,
        lo: Tree<Box<UniEntry>>,
        hi: Tree<Box<UniEntry>>,
        evs: &CapVec<UniTokEvent>,
        r: Result<(), u64>,
        fin: bool,
        Ghost(m0): Ghost<Map<u64, Box<UniEntry>>>,
        Ghost(h0): Ghost<Map<u64, UHist>>,
        Ghost(h): Ghost<nat>,
        out: &mut CapVec<Output>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(bud).n() >= c_join2() * (h + 1) + uni_tok::c_uni_drop() + 2 + evs@.len(),
            !old(self).closed,
            old(self).ctrl_inv(),
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
            evs.wf(),
            uni_tok::ev_fs(evs@),
            tbl(lo, 2),
            tbl(hi, 2),
            keys_lt(lo, e.id),
            keys_gt(hi, e.id),
            e.id % 4 == 2,
            ht(lo) <= h,
            ht(hi) <= h,
            seq(lo).len() + seq(hi).len() < H3_MAX_PEER_UNI,
            tv(lo).union_prefer_right(tv(hi)) == m0.remove(e.id),
            unis_ok(m0, h0),
            uni_dom(m0, old(self).uset@),
            old(self).uhist@ == h0.insert(e.id, uni_hist_of(e)),
            e.stream.mem_ok(),
            r is Ok && !fin ==> e.stream.wf() && !e.stream.done(),
            tbl(old(self).reqs, 0),
            reqs_ok(tv(old(self).reqs), old(self).rhist@),
            req_dom(tv(old(self).reqs), old(self).rstate@),
            seq(old(self).reqs).len() <= H3_MAX_PEER_STREAMS,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(self).uhist == old(self).uhist,
            final(self).seen == old(self).seen,
            final(self).ctrl == old(self).ctrl,
            final(self).goaways == old(self).goaways,
            final(self).highest == old(self).highest,
            final(self).goaway == old(self).goaway,
            final(self).started == old(self).started,
            final(self).rhist == old(self).rhist,
            final(self).rstate == old(self).rstate,
            r is Err ==> final(self).closed && final(self).wf() && extends(old(out)@, final(out)@) && added(old(out)@, final(out)@) == seq![
                SpecOutput::CloseConnection { code: r->Err_0 },
            ] && final(self).peer_max == old(self).peer_max && final(self).uset@ == old(self).uset@.remove(e.id),
            r is Ok ==> !final(self).closed && *final(out) == *old(out) && final(self).peer_max == events_fs(uni_tok::views(evs@), old(self).peer_max)
                && final(self).uset@ == (if fin {
                old(self).uset@.remove(e.id)
            } else {
                old(self).uset@.insert(e.id)
            }) && tables_ok(final(self).reqs, final(self).unis, final(self).rhist@, final(self).uhist@, final(self).rstate@, final(self).uset@),
            old(bud).n() - final(bud).n() <= c_join2() * (h + 1) + uni_tok::c_uni_drop() + 2 + evs@.len(),
    {
        proof {
            lemma_tbl_sizes();
        }
        let ghost id = e.id;
        match r {
            Err(c) => {
                // The stream is dropped; the connection closes.
                let ghost us0 = self.uset@;
                let j = tbl_join_b(lo, hi, Ghost(id), Ghost(2), Ghost(h), Tracked(bud));
                self.unis = j;
                self.uset = Ghost(self.uset@.remove(id));
                proof {
                    lemma_uni_del(m0, h0, self.uhist@, us0, id);
                    lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
                }
                e.stream.discard(Tracked(bud));
                self.close(c, out);
                // The close's output.
                tick(Tracked(bud), 1);
            },
            Ok(()) => {
                self.apply_settings_b(evs, Tracked(bud));
                self.uni_store_b(e, lo, hi, fin, Ghost(m0), Ghost(h0), Ghost(h), Tracked(bud));
            },
        }
    }

    /// A uni stream fed without error: kept (put back), or dropped at its FIN.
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
            old(bud).n() >= c_join2() * (h + 1) + uni_tok::c_uni_drop() + 1,
            tbl(lo, 2),
            tbl(hi, 2),
            keys_lt(lo, e.id),
            keys_gt(hi, e.id),
            e.id % 4 == 2,
            ht(lo) <= h,
            ht(hi) <= h,
            seq(lo).len() + seq(hi).len() < H3_MAX_PEER_UNI,
            tv(lo).union_prefer_right(tv(hi)) == m0.remove(e.id),
            unis_ok(m0, h0),
            uni_dom(m0, old(self).uset@),
            old(self).uhist@ == h0.insert(e.id, uni_hist_of(e)),
            e.stream.mem_ok(),
            !fin ==> e.stream.wf() && !e.stream.done(),
            tbl(old(self).reqs, 0),
            reqs_ok(tv(old(self).reqs), old(self).rhist@),
            req_dom(tv(old(self).reqs), old(self).rstate@),
            seq(old(self).reqs).len() <= H3_MAX_PEER_STREAMS,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            tables_ok(final(self).reqs, final(self).unis, final(self).rhist@, final(self).uhist@, final(self).rstate@, final(self).uset@),
            *final(self) == (H3Conn { unis: final(self).unis, uset: final(self).uset, ..*old(self) }),
            final(self).uset@ == (if fin {
                old(self).uset@.remove(e.id)
            } else {
                old(self).uset@.insert(e.id)
            }),
            old(bud).n() - final(bud).n() <= c_join2() * (h + 1) + uni_tok::c_uni_drop() + 1,
    {
        proof {
            lemma_tbl_sizes();
        }
        let ghost id = e.id;
        proof {
            lemma_in_consts();
        }
        if !fin {
            let b = Box::new(e);
            proof {
                lemma_uni_set(m0, h0, self.uset@, b);
            }
            let j = uni_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
            // The new box.
            let ghost ask0 = *bud;
            tick(Tracked(bud), 1);
            proof {
                lemma_ask_sizes();
                Budget::ask(bud, UNI_BOX_BYTES as nat);
                lemma_owed_up(ask0, *bud, 1, UNI_BOX_BYTES as nat);
            }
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
            e.stream.discard(Tracked(bud));
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-9
    //# Implementations MUST ignore unknown or unsupported values in all
    //# extensible protocol elements.
    /// The peer's SETTINGS_MAX_FIELD_SECTION_SIZE from a call's events: each SETTINGS event carries its fold (`fs`),
    /// so one step per event.
    pub(super) fn apply_settings_b(&mut self, evs: &CapVec<UniTokEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= 1 + evs@.len(),
            evs.wf(),
            uni_tok::ev_fs(evs@),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            final(self).peer_max == events_fs(uni_tok::views(evs@), old(self).peer_max),
            *final(self) == (H3Conn { peer_max: final(self).peer_max, ..*old(self) }),
            old(bud).n() - final(bud).n() <= 1 + evs@.len(),
    {
        let ghost ev = uni_tok::views(evs@);
        let ghost b0 = bud.n();
        tick(Tracked(bud), 1);
        let mut k: usize = 0;
        proof {
            assert(ev.take(0) =~= Seq::<SpecUniEvent>::empty());
        }
        while k < evs.len()
            invariant
                owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
                bud.asked() <= old(bud).asked(),
                evs.wf(),
                k <= evs@.len(),
                ev == uni_tok::views(evs@),
                uni_tok::ev_fs(evs@),
                *self == (H3Conn { peer_max: self.peer_max, ..*old(self) }),
                self.peer_max == events_fs(ev.take(k as int), old(self).peer_max),
                b0 == old(bud).n(),
                b0 >= 1 + evs@.len(),
                b0 - bud.n() <= 1 + k,
            decreases evs@.len() - k,
        {
            proof {
                assert(ev.take(k + 1).drop_last() =~= ev.take(k as int));
                assert(ev.take(k + 1).last() == evs@[k as int]@);
            }
            tick(Tracked(bud), 1);
            if let UniTokEvent::PeerSettings { fs, pairs } = evs.index(k) {
                proof {
                    uni_tok::lemma_pairs_fs_or(pairs@, self.peer_max);
                    assert(*fs == pairs_fs(pairs@, None));
                }
                if let Some(v) = fs {
                    self.peer_max = Some(*v);
                }
            }
            k += 1;
        }
        proof {
            assert(ev.take(evs@.len() as int) =~= ev);
        }
    }

    /// Our sending part of request stream `id` ends (a response, or the peer's STOP_SENDING); the entry is dropped once
    /// the peer's has too.
    pub(super) fn end_send_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
            old(self).wf(),
            !old(self).closed,
            old(self).req_known(id),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(self).wf(),
            *final(self) == (H3Conn { reqs: final(self).reqs, rstate: final(self).rstate, ..*old(self) }),
            frame(*old(self), *final(self), Some(id)),
            !final(self).req_respondable(id),
            final(self).req_receiving(id) == old(self).req_receiving(id),
            final(self).req_known(id) ==> final(self).req_state(id) == Some(
                ReqState { send_open: false, ..old(self).req_state(id)->0 },
            ),
            !final(self).req_known(id) ==> old(self).req_state(id)->0.fin_seen,
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
    {
        proof {
            lemma_tbl_sizes();
        }
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            lemma_in_consts();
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
            let ghost ask0 = *bud;
            tick(Tracked(bud), 1);
            proof {
                lemma_ask_sizes();
                Budget::ask(bud, REQ_BOX_BYTES as nat);
                lemma_owed_up(ask0, *bud, 1, REQ_BOX_BYTES as nat);
            }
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
            }
            drop_req_b(e, Tracked(bud));
        }
        proof {
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
        }
    }

    /// Our response head was sent with the body to follow: request stream `id` keeps its sending part open and records
    /// it (`resp_open`, and `no_content` when the response admits none), for `send_body`. The entry is kept (its sending
    /// part is open).
    pub(super) fn resp_head_sent_b(&mut self, id: u64, no_content: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
            old(self).wf(),
            !old(self).closed,
            old(self).req_known(id),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(self).wf(),
            *final(self) == (H3Conn { reqs: final(self).reqs, rstate: final(self).rstate, ..*old(self) }),
            frame(*old(self), *final(self), Some(id)),
            final(self).req_state(id) == Some(ReqState { resp_open: true, no_content, ..old(self).req_state(id)->0 }),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
    {
        let ghost c0 = *self;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
            lemma_in_consts();
        }
        let t = self.reqs.take();
        let (lo, got, hi) = req_take_w_b(t, id, Tracked(bud));
        let mut e = *got.unwrap();
        tick(Tracked(bud), 1);
        e.resp_open = true;
        e.no_content = no_content;
        let b = Box::new(e);
        proof {
            lemma_req_set(m0, c0.rhist@, c0.rstate@, b);
            assert(c0.rhist@.insert(id, req_hist_of(e)) =~= c0.rhist@);
        }
        let j = req_put_w_b(lo, b, hi, Ghost(h), Tracked(bud));
        // The new box.
        let ghost ask0 = *bud;
        tick(Tracked(bud), 1);
        proof {
            lemma_ask_sizes();
            Budget::ask(bud, REQ_BOX_BYTES as nat);
            lemma_owed_up(ask0, *bud, 1, REQ_BOX_BYTES as nat);
        }
        self.reqs = j;
        self.rstate = Ghost(self.rstate@.insert(id, state_of(e)));
        proof {
            lemma_map_put(m0, id, b);
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
        }
    }

    /// `on_stream_reset`'s ensures, with the budget's drop `spent`.
    pub open spec fn on_stream_reset_ensures_b(old: H3Conn, new: H3Conn, stream_id: u64, _code: u64, old_out: CapVec<Output>, new_out: CapVec<Output>, spent: int) -> bool {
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
        &&& spent <= x_in(0, ht_of(old, stream_id))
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
    /// The peer reset stream `stream_id`: a critical uni stream closes the connection; any other tracked stream is
    /// forgotten (a request's sending part reset if still open, or if none of its data arrived). A caller reports no
    /// reset after the stream's FIN (quic does not: RFC 9000 §3.2, "Data Recvd").
    pub fn on_stream_reset_b(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= x_in(0, ht_of(*old(self), stream_id)),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            Self::on_stream_reset_ensures_b(*old(self), *final(self), stream_id, _code, *old(out), *final(out), old(bud).n() - final(bud).n()),
    {
        proof {
            lemma_tbl_sizes();
        }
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
            lemma_in_consts();
        }
        if stream_id % 4 == 2 {
            let ghost m0 = tv(self.unis);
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

    /// Forgets uni stream `id` (not critical), dropping its machine.
    pub(super) fn reset_uni_b(&mut self, id: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + uni_tok::c_uni_drop() + 1,
            old(self).wf(),
            !old(self).closed,
            id % 4 == 2,
            old(self).uset@.contains(id),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(self).wf(),
            *final(self) == (H3Conn { unis: final(self).unis, uset: final(self).uset, ..*old(self) }),
            final(self).uset@ == old(self).uset@.remove(id),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).unis) + 1) + c_join2() * (ht(old(self).unis) + 1) + uni_tok::c_uni_drop() + 1,
    {
        proof {
            lemma_tbl_sizes();
        }
        let ghost c0 = *self;
        let ghost m0 = tv(self.unis);
        let ghost h = ht(self.unis);
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_uni_get(m0, c0.uhist@, c0.uset@, id);
        }
        let t = self.unis.take();
        let (lo, got, hi) = uni_take_w_b(t, id, Tracked(bud));
        let j = tbl_join_b(lo, hi, Ghost(id), Ghost(2), Ghost(h), Tracked(bud));
        self.unis = j;
        self.uset = Ghost(self.uset@.remove(id));
        proof {
            lemma_uni_del(m0, c0.uhist@, c0.uhist@, c0.uset@, id);
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
        }
        if let Some(b) = got {
            let e = *b;
            proof {
                e.stream.lemma_live_mem();
            }
            // The box, then the machine.
            tick(Tracked(bud), 1);
            e.stream.discard(Tracked(bud));
        }
    }

    /// Forgets request stream `id`, dropping its entry; our sending part is reset if still open, or never used.
    pub(super) fn reset_req_b(&mut self, id: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
            old(self).wf(),
            !old(self).closed,
            id % 4 == 0,
            old(out).wf(),
            old(out)@.len() + 1 <= old(out).cap(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            final(self).wf(),
            *final(self) == (H3Conn { reqs: final(self).reqs, rstate: final(self).rstate, ..*old(self) }),
            final(self).rstate@ == old(self).rstate@.remove(id),
            final(out).wf(),
            final(out).cap() == old(out).cap(),
            final(out)@.len() <= old(out)@.len() + 1,
            extends(old(out)@, final(out)@),
            added(old(out)@, final(out)@) == reset_outs(id, old(self).req_state(id)),
            outs_ok(added(old(out)@, final(out)@), false),
            writes_on(added(old(out)@, final(out)@), 3) == Seq::<u8>::empty(),
            old(bud).n() - final(bud).n() <= c_take() * (ht(old(self).reqs) + 1) + c_join2() * (ht(old(self).reqs) + 1) + c_req_drop() + 2,
    {
        proof {
            lemma_tbl_sizes();
        }
        let ghost c0 = *self;
        let ghost o0 = out@;
        let ghost m0 = tv(self.reqs);
        let ghost h = ht(self.reqs);
        proof {
            lemma_added_refl(o0);
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(m0, c0.rhist@, c0.rstate@, id);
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
            // The box, then the entry.
            tick(Tracked(bud), 1);
            drop_req_b(e, Tracked(bud));
        } else {
            // Never seen: the reset overtook the stream's data, and our sending part is still open.
            let w = Output::ResetStream { stream_id: id, code: H3_REQUEST_INCOMPLETE };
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
            lemma_tables_close(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            assert(writes_on(Seq::<SpecOutput>::empty(), 3) == Seq::<u8>::empty());
        }
    }

    /// `on_stop_sending`'s ensures, with the budget's drop `spent`.
    pub open spec fn on_stop_sending_ensures_b(old: H3Conn, new: H3Conn, stream_id: u64, _code: u64, old_out: CapVec<Output>, new_out: CapVec<Output>, spent: int) -> bool {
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
        // Ruling H34F-R16: a request stream is dropped only once its FIN was seen.
        &&& !old.closed() && old.req_known(stream_id) && !new.req_known(stream_id) ==> old.req_state(stream_id)->0.fin_seen
        &&& spent <= x_in(0, ht_of(old, stream_id))
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
    //# The
    //# sender MUST NOT close the control stream, and the receiver MUST NOT
    //# request that the sender close the control stream.
    /// The peer's STOP_SENDING on stream `stream_id`: on our control stream it closes the connection; on a request
    /// stream our sending part ends.
    pub fn on_stop_sending_b(&mut self, stream_id: u64, _code: u64, out: &mut CapVec<Output>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= x_in(0, ht_of(*old(self), stream_id)),
            old(self).wf(),
            old(out).wf(),
            old(out)@.len() + MAX_OUTS <= old(out).cap(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() <= old(bud).asked() + m_put_box(),
            Self::on_stop_sending_ensures_b(*old(self), *final(self), stream_id, _code, *old(out), *final(out), old(bud).n() - final(bud).n()),
            uni_kept(*old(self), *final(self), stream_id),
    {
        proof {
            lemma_tbl_sizes();
        }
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
            lemma_in_consts();
        }
        if stream_id == 3 {
            self.close(H3_CLOSED_CRITICAL_STREAM, out);
            // The close's output.
            tick(Tracked(bud), 1);
            proof {
                let (o, n) = (*old(self), *self);
                assert(out.wf() && out.cap() == old(out).cap() && out@.len() <= old(out)@.len() + MAX_OUTS);
                assert(step(o, n, old(out)@, out@));
                assert(n.goaways() == o.goaways());
                assert(frame(o, n, Some(stream_id)));
                assert(n.peer_max_field_section() == o.peer_max_field_section());
                assert(!n.req_respondable(stream_id));
                assert(n.req_hist(stream_id) == o.req_hist(stream_id));
                assert(n.highest_accepted() == o.highest_accepted());
                assert(n.uni_seen() == o.uni_seen());
                assert(old(bud).n() - bud.n() <= x_in(0, ht_of(o, stream_id)));
            }
            return;
        }
        if stream_id % 4 != 0 {
            // No request stream: request keys are 0 mod 4 (`tbl(reqs, 0)`).
            proof {
                Self::lemma_idle(*self, out@);
                lemma_added_refl(out@);
                assert(!c0.req_known(stream_id));
                assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
                assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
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
            lemma_lvl(ht(c0.reqs) + 1);
            assert(ht_of(c0, stream_id) == ht(c0.reqs));
            let (o, n) = (*old(self), *self);
            assert(step(o, n, old(out)@, out@));
            assert(frame(o, n, Some(stream_id)));
            assert(!n.req_respondable(stream_id));
            assert(n.req_hist(stream_id) == o.req_hist(stream_id));
            assert(old(bud).n() - bud.n() <= x_in(0, ht_of(o, stream_id)));
            lemma_added_refl(old(out)@);
            assert(added(old(out)@, out@) == Seq::<SpecOutput>::empty());
            assert(!n.closed());
            assert(n.req_receiving(stream_id) == o.req_receiving(stream_id));
            assert(n.req_known(stream_id) ==> o.req_known(stream_id) && n.req_state(stream_id) == Some(
                ReqState { send_open: false, ..o.req_state(stream_id)->0 },
            ));
            assert(n.goaways() == o.goaways());
            assert(n.peer_max_field_section() == o.peer_max_field_section());
            assert(n.highest_accepted() == o.highest_accepted());
            assert(n.uni_seen() == o.uni_seen());
            assert(out.wf() && out.cap() == old(out).cap() && out@.len() <= old(out)@.len() + MAX_OUTS);
        }
    }
}

/// The table charges per level add up to `c_map()`.
pub(super) proof fn lemma_lvl(h1: nat)
    ensures
        c_get() * h1 + c_take() * h1 + c_join2() * h1 == c_map() * h1,
        c_take() * h1 + c_join() * h1 <= c_map() * h1,
{
    lemma_in_consts();
    assert(c_get() * h1 + c_take() * h1 + c_join2() * h1 == c_map() * h1) by (nonlinear_arith)
        requires
            c_get() == 1,
            c_take() == 44,
            c_join2() == 13,
            c_map() == 58,
    ;
    assert(c_take() * h1 + c_join() * h1 <= c_map() * h1) by (nonlinear_arith)
        requires
            c_take() == 44,
            c_join() == 6,
            c_map() == 58,
    ;
}

} // verus!
