//! `send_response`.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use byteq::budget::{tick, Budget};
// A spec fn: erased from a plain (non-Verus) build, so imported only where ghost code is kept.
#[cfg(verus_keep_ghost)]
use crate::api::{allowed_h3_body_err, allowed_h3_response_err, h3_body_too_long, h3_resp_too_long};

verus! {

// =============================================================================
// The budget form (F-H3 H37)
// =============================================================================

/// `send_response_b`'s cost per byte of the response (its section and body, one unit for the call).
pub open spec fn c_resp() -> nat {
    0x80
}

/// `send_response_b`'s budget, in plain sums: the checks and the write, then the entry's end (split for the rlimit: the
/// products are opened here only).
proof fn lemma_resp_cost(h1: nat, r: SpecResponse, had: int)
    requires
        had >= c_resp() * (fields_size(resp_fields(r)) + r.body.len() + 1) + c_map() * h1 + k_resp(),
    ensures
        fields_size(resp_fields(r)) == 42 + lines_size(r.headers),
        lines_size(r.headers) >= 0,
        resp_spent(h1, r) + c_take() * h1 + c_join2() * h1 + c_req_drop() + 2 <= c_resp() * (fields_size(resp_fields(r))
            + r.body.len() + 1) + c_map() * h1 + k_resp(),
{
    lemma_resp_fields_size(r);
    lemma_ls_nonneg(r.headers);
    lemma_in_consts();
    assert(c_take() * h1 + c_join2() * h1 == 57 * h1);
    assert(c_map() * h1 == 58 * h1);
    let fs = fields_size(resp_fields(r));
    assert(c_resp() * (fs + r.body.len() + 1) == 128 * fs + 128 * r.body.len() + 128);
}

/// What `send_response_b` spends until the write is done.
spec fn resp_spent(h1: nat, r: SpecResponse) -> int {
    2 + h1 + 1 + 10 * lines_size(r.headers) + 2 + c_wr(fields_size(resp_fields(r)) as nat, r.body.len())
}

/// `send_response_b`'s fixed cost: its own and its checks' constants, and the entry dropped once the request has ended
/// both ways (`c_req_drop`).
pub open spec fn k_resp() -> nat {
    0x1000
}

impl H3Conn {
    /// `send_response`'s ensures over the one fresh output buffer `send_response_b` returns.
    pub open spec fn send_response_ensures_b(old: H3Conn, new: H3Conn, stream_id: u64, resp: &Response, fin: bool, new_out: Seq<Output>, r: Result<(), ()>) -> bool {
        &&& step(old, new, Seq::<Output>::empty(), new_out)
        &&& new.goaways() == old.goaways()
        &&& new.closed() == old.closed()
        // A closed connection is left as it is.
        &&& old.closed() ==> new == old
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& frame(old, new, Some(stream_id))
        &&& new.req_hist(stream_id) == old.req_hist(stream_id)
        &&& new.req_receiving(stream_id) == old.req_receiving(stream_id)
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
        &&& r is Ok ==> !old.closed() && old.req_answerable(stream_id) && valid_response_f(
            resp@,
            old.req_state(stream_id)->0.is_head,
            fin,
        ) && fits_peer(old.peer_max_field_section(), fields_size(resp_fields(resp@)))
            && one_response_f(added(Seq::<Output>::empty(), new_out), stream_id, resp@, fin)
            && !new.req_answerable(stream_id) && (fin ==> !new.req_respondable(stream_id) && (new.req_known(
            stream_id,
        ) ==> new.req_state(stream_id) == Some(
            ReqState { send_open: false, ..old.req_state(stream_id)->0 },
        ))) && (!fin ==> new.req_state(stream_id) == Some(
            ReqState { resp_open: true, no_content: status_no_content(resp@.status), ..old.req_state(stream_id)->0 },
        ))
        &&& r is Err ==> new_out == Seq::<Output>::empty() && new.req_state(stream_id) == old.req_state(stream_id)
        // A refusal changes nothing.
        &&& r is Err ==> new == old
        &&& old.closed() || !old.req_answerable(stream_id) || !valid_response_f(
            resp@,
            old.req_state(stream_id)->0.is_head,
            fin,
        ) ==> r is Err
    }

    //= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.6
    //# Since the 205 status code implies that no additional content will be
    //# provided, a server MUST NOT generate content in a 205 response.
    /// `send_body`'s ensures over the one fresh output buffer `send_body_b` returns.
    pub open spec fn send_body_ensures_b(old: H3Conn, new: H3Conn, stream_id: u64, data: Seq<u8>, fin: bool, new_out: Seq<Output>, r: Result<(), ()>) -> bool {
        &&& step(old, new, Seq::<Output>::empty(), new_out)
        &&& new.goaways() == old.goaways()
        &&& new.closed() == old.closed()
        // A closed connection is left as it is.
        &&& old.closed() ==> new == old
        &&& new.peer_max_field_section() == old.peer_max_field_section()
        &&& frame(old, new, Some(stream_id))
        &&& new.req_hist(stream_id) == old.req_hist(stream_id)
        &&& new.req_receiving(stream_id) == old.req_receiving(stream_id)
        &&& new.highest_accepted() == old.highest_accepted()
        &&& new.uni_seen() == old.uni_seen()
        &&& r is Ok ==> !old.closed() && old.req_body_open(stream_id) && !((old.req_state(stream_id)->0.is_head
            || old.req_state(stream_id)->0.no_content) && data.len() > 0) && !h3_body_too_long(data) && body_piece_outs(
            added(Seq::<Output>::empty(), new_out),
            stream_id,
            data,
            fin,
        ) && (fin ==> !new.req_body_open(stream_id) && !new.req_respondable(stream_id) && (new.req_known(
            stream_id,
        ) ==> new.req_state(stream_id) == Some(
            ReqState { send_open: false, ..old.req_state(stream_id)->0 },
        ))) && (!fin ==> new.req_state(stream_id) == old.req_state(stream_id))
        &&& r is Err ==> new_out == Seq::<Output>::empty() && new.req_state(stream_id) == old.req_state(stream_id)
        // A refusal changes nothing.
        &&& r is Err ==> new == old
        &&& old.closed() || !old.req_body_open(stream_id) || ((old.req_state(stream_id)->0.is_head
            || old.req_state(stream_id)->0.no_content) && data.len() > 0)
            ==> r is Err
    }

    /// What `send_response_b` guarantees when it refuses: nothing written, nothing changed (split for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_refused(self, stream_id: u64, resp: &Response, fin: bool, out: Seq<Output>)
        requires
            self.wf(),
            out.len() == 0,
            self.closed() || !self.req_answerable(stream_id) || !valid_response_f(
                resp@,
                self.req_state(stream_id)->0.is_head,
                fin,
            ) || !fits_peer(self.peer_max_field_section(), fields_size(resp_fields(resp@))) || h3_resp_too_long(resp@),
        ensures
            Self::send_response_ensures_b(self, self, stream_id, resp, fin, out, Err(())),
            allowed_h3_response_err(self.spec_h3(), stream_id, resp@, fin),
            uni_kept(self, self, stream_id),
    {
        hide(one_response_f);
        hide(valid_response_f);
        assert(out =~= Seq::<Output>::empty());
        lemma_view_resp_err(self, stream_id, resp@, fin);
        Self::lemma_idle(self, out);
    }

    /// `send_response_b`'s checks that need no peer limit: the connection is open, stream `stream_id` has a request
    /// whose one response has not begun, and `resp` is well formed for it (split for the rlimit).
    #[verifier::spinoff_prover]
    fn may_respond_b(&self, stream_id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= (ht_of(*self, stream_id) + 1) + 1 + 10 * lines_size(fields_view(resp.headers@)) + 2,
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            r == (!self.closed && self.req_answerable(stream_id) && valid_response_f(
                resp@,
                self.req_state(stream_id)->0.is_head,
                fin,
            )),
            r ==> stream_id % 4 == 0 && tv(self.reqs).contains_key(stream_id),
            old(b).n() - final(b).n() <= (ht_of(*self, stream_id) + 1) + 1 + 10 * lines_size(fields_view(resp.headers@)) + 2,
    {
        hide(valid_response_f);
        proof {
            lemma_tbl_sizes();
            lemma_ls_nonneg(resp@.headers);
            assert(resp@.headers == fields_view(resp.headers@));
            lemma_in_consts();
        }
        if self.closed {
            return false;
        }
        proof {
            lemma_tables_open(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_req_get(tv(self.reqs), self.rhist@, self.rstate@, stream_id);
        }
        if stream_id % 4 != 0 {
            // No request stream: request keys are 0 mod 4 (`req_entry_ok`).
            return false;
        }
        let (head, send_open, resp_open, is_head) = match tbl_get_b(&self.reqs, stream_id, Tracked(b)) {
            Some(e) => (e.head, e.send_open, e.resp_open, e.is_head),
            None => {
                return false;
            },
        };
        if !(head && send_open && !resp_open) {
            return false;
        }
        proof {
            assert(self.req_state(stream_id)->0.is_head == is_head);
        }
        check_response_b(resp, is_head, fin, Tracked(b))
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
    //# After sending a final
    //# response, the server MUST close the stream for sending.
    /// `send_response` on the Budget API: its outputs by move, in a buffer of one slot. The head and `resp.body` as the
    /// first piece go out as one write, with FIN if `fin`; without it the sending part stays open for `send_body`.
    /// `Err` only where `allowed_h3_response_err` allows (the connection closed, no request to answer or its one
    /// response already begun, a malformed response, a section over the peer's limit, a response no frame can carry
    /// or whose wire cannot fit `usize`).
    #[verifier::spinoff_prover]
    pub fn send_response_b(&mut self, stream_id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= c_resp() * (fields_size(resp_fields(resp@)) + resp@.body.len() + 1) + c_map() * (ht_of(*old(self), stream_id) + 1)
                + k_resp(),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_respond(fields_size(resp_fields(resp@)) as nat + resp@.body.len()),
            r.1.wf(),
            r.1.cap() == 1,
            r.1@.len() <= r.1.cap(),
            Self::send_response_ensures_b(*old(self), *final(self), stream_id, resp, fin, r.1@, r.0),
            r.0 is Err ==> old(self).closed() || !old(self).req_answerable(stream_id) || !valid_response_f(
                resp@,
                old(self).req_state(stream_id)->0.is_head,
                fin,
            ) || !fits_peer(old(self).peer_max_field_section(), fields_size(resp_fields(resp@)))
                || h3_resp_too_long(resp@),
            r.0 is Err ==> allowed_h3_response_err(old(self).spec_h3(), stream_id, resp@, fin),
            // Ruling H34F-R20: the stream is forgotten only once its FIN was seen (`end_send_b`).
            old(self).req_known(stream_id) && !final(self).req_known(stream_id) ==> old(self).req_state(stream_id)->0.fin_seen,
            uni_kept(*old(self), *final(self), stream_id),
            old(b).n() - final(b).n() <= c_resp() * (fields_size(resp_fields(resp@)) + resp@.body.len() + 1) + c_map() * (ht_of(*old(self), stream_id) + 1)
                + k_resp(),
    {
        hide(one_response_f);
        hide(valid_response_f);
        hide(fits_peer);
        hide(resp_fields);
        hide(ctrl_preamble);
        hide(goaway_frames);
        hide(spec_frame_bytes);
        hide(spec_frame_header_bytes);
        hide(spec_varint);
        hide(spec_pairs_bytes);
        hide(rfc_frame_header);
        hide(response_wire);
        proof {
            lemma_tbl_sizes();
        }
        let ghost c0 = *self;
        let ghost b0 = b.n();
        let ghost ask0 = *b;
        proof {
            assert(resp@.headers == fields_view(resp.headers@));
            lemma_resp_cost(ht_of(c0, stream_id) + 1, resp@, b0 as int);
        }
        tick(Tracked(b), 1);
        tick(Tracked(b), 1);
        let mut out: CapVec<Output> = CapVec::new(1);
        proof {
            lemma_ask_sizes();
            Budget::ask_slots(b, ask0, 1 as nat, slot_bytes::<Output>());
            lemma_out_slot();
        }
        let ghost o0 = out@;
        if !self.may_respond_b(stream_id, resp, fin, Tracked(b)) {
            proof {
                c0.lemma_refused(stream_id, resp, fin, out@);
            }
            return (Err(()), out);
        }
        //= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
        //# An HTTP implementation MUST NOT send frames or requests that would be
        //# invalid based on its current understanding of the peer's settings.
        if !write_response_b(stream_id, resp, self.peer_max, fin, &mut out, Tracked(b)) {
            proof {
                c0.lemma_refused(stream_id, resp, fin, out@);
            }
            return (Err(()), out);
        }
        proof {
            assert(ht_of(c0, stream_id) == ht(c0.reqs));
            assert(b0 - b.n() <= resp_spent(ht_of(c0, stream_id) + 1, resp@));
        }
        if fin {
            self.end_send_b(stream_id, Tracked(b));
        } else {
            self.resp_head_sent_b(stream_id, status_no_content_x(resp.status), Tracked(b));
        }
        proof {
            reveal(one_response_f);
            lemma_m_put_box();
            let a = added(o0, out@);
            assert(stream_id % 4 == 0);
            assert(a[0] == a.take(1)[0]);
            assert(ctrl_free(a[0]));
            lemma_writes_none(a, 3);
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
        }
        (Ok(()), out)
    }

    //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
    //# A server
    //# sends zero or more interim HTTP responses on the same stream as the
    //# request, followed by a single final HTTP response, as detailed below.
    /// `send_body` on the Budget API: one piece of the response body, as one DATA frame (none if empty) in one write,
    /// with FIN if `fin` (which ends our sending part). `Err` only where `allowed_h3_body_err` allows.
    #[verifier::spinoff_prover]
    pub fn send_body_b(&mut self, stream_id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= c_wb(data@.len()) + c_map() * (ht_of(*old(self), stream_id) + 1) + k_resp(),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_body(data@.len() as nat),
            r.1.wf(),
            r.1.cap() == 1,
            r.1@.len() <= r.1.cap(),
            Self::send_body_ensures_b(*old(self), *final(self), stream_id, data@, fin, r.1@, r.0),
            r.0 is Err ==> old(self).closed() || !old(self).req_body_open(stream_id) || ((old(self).req_state(stream_id)->0.is_head
                || old(self).req_state(stream_id)->0.no_content) && data@.len() > 0) || h3_body_too_long(data@),
            r.0 is Err ==> allowed_h3_body_err(old(self).spec_h3(), stream_id, data@),
            // Ruling H34F-R20: the stream is forgotten only once its FIN was seen (`end_send_b`).
            old(self).req_known(stream_id) && !final(self).req_known(stream_id) ==> old(self).req_state(stream_id)->0.fin_seen,
            uni_kept(*old(self), *final(self), stream_id),
            old(b).n() - final(b).n() <= c_wb(data@.len()) + c_map() * (ht_of(*old(self), stream_id) + 1) + k_resp(),
    {
        hide(body_piece_outs);
        proof {
            lemma_tbl_sizes();
        }
        let ghost c0 = *self;
        proof {
            lemma_view_body_err(c0, stream_id, data@);
            lemma_in_consts();
        }
        let ghost ask0 = *b;
        tick(Tracked(b), 1);
        tick(Tracked(b), 1);
        let mut out: CapVec<Output> = CapVec::new(1);
        proof {
            lemma_ask_sizes();
            Budget::ask_slots(b, ask0, 1 as nat, slot_bytes::<Output>());
            lemma_out_slot();
        }
        let ghost o0 = out@;
        proof {
            Self::lemma_idle(*self, out@);
        }
        if self.closed {
            return (Err(()), out);
        }
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, stream_id);
        }
        if stream_id % 4 != 0 {
            return (Err(()), out);
        }
        let g = tbl_get_b(&self.reqs, stream_id, Tracked(b));
        let (send_open, resp_open, no_content) = match g {
            Some(e) => (e.send_open, e.resp_open, e.is_head || e.no_content),
            None => {
                return (Err(()), out);
            },
        };
        if !(send_open && resp_open) {
            return (Err(()), out);
        }
        // A HEAD response carries no content (RFC 9110 §9.3.2; `valid_response`'s rule for HEAD), nor does a 204, 205 or
        // 304 (§15.3.5, §15.3.6, §15.4.5; its rule for the first piece).
        if no_content && data.len() > 0 {
            return (Err(()), out);
        }
        if !write_body_b(stream_id, data, fin, &mut out, Tracked(b)) {
            return (Err(()), out);
        }
        proof {
            assert(ht_of(c0, stream_id) == ht(c0.reqs));
            let h1 = ht(c0.reqs) + 1;
            assert(c_take() * h1 + c_join2() * h1 == 57 * h1);
            assert(c_map() * h1 == 58 * h1);
            assert(b.n() >= c_take() * h1 + c_join2() * h1 + c_req_drop() + 2);
        }
        if fin {
            self.end_send_b(stream_id, Tracked(b));
        }
        proof {
            let a = added(o0, out@);
            reveal(body_piece_outs);
            if a.len() > 0 {
                assert(a[0] == a.take(1)[0]);
                assert(ctrl_free(a[0]));
                lemma_writes_none(a, 3);
            } else {
                assert(writes_on(a, 3) == Seq::<u8>::empty());
            }
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
        }
        (Ok(()), out)
    }
}

} // verus!
