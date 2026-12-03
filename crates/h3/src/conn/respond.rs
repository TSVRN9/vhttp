//! `send_response`.
use super::*;

verus! {

impl H3Conn {
    //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
    //# After sending a final
    //# response, the server MUST close the stream for sending.
    /// Sends `resp` on request stream `stream_id`: HEADERS (`:status` first), then DATA if the
    /// body is non-empty, then FIN. `Err` with nothing written if the connection is closed,
    /// `resp` would be malformed for this request (`check_response`; a HEAD request, tracked per
    /// stream, takes no content), the stream has no delivered request or
    /// already has a response, or the field section exceeds the peer's limit.
    ///
    /// Caller's obligation (RFC 9110 §8.6 MUST NOT; the transport can't check it): on a response
    /// to HEAD, or a 304, a `content-length` must be the length a GET would have had (a 200).
    #[verifier::spinoff_prover]
    pub fn send_response(&mut self, stream_id: u64, resp: &Response, out: &mut Vec<Output>) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
        ensures
            step(*old(self), *final(self), old(out)@, final(out)@),
            final(self).goaways() == old(self).goaways(),
            final(self).closed() == old(self).closed(),
            final(self).peer_max_field_section() == old(self).peer_max_field_section(),
            frame(*old(self), *final(self), Some(stream_id)),
            final(self).req_hist(stream_id) == old(self).req_hist(stream_id),
            final(self).req_receiving(stream_id) == old(self).req_receiving(stream_id),
            final(self).highest_accepted() == old(self).highest_accepted(),
            final(self).uni_seen() == old(self).uni_seen(),
            r is Ok ==> !old(self).closed() && old(self).req_respondable(stream_id) && valid_response(
                resp@,
                old(self).req_state(stream_id)->0.is_head,
            ) && fits_peer(old(self).peer_max_field_section(), fields_size(resp_fields(resp@)))
                && one_response(added(old(out)@, final(out)@), stream_id, resp@) && !final(self).req_respondable(stream_id)
                && (final(self).req_known(stream_id) ==> final(self).req_state(stream_id) == Some(
                ReqState { send_open: false, ..old(self).req_state(stream_id)->0 },
            )),
            r is Err ==> final(out)@ == old(out)@ && final(self).req_state(stream_id) == old(self).req_state(stream_id),
            old(self).closed() || !old(self).req_respondable(stream_id) || !valid_response(
                resp@,
                old(self).req_state(stream_id)->0.is_head,
            ) ==> r is Err,
    {
        hide(one_response);
        hide(valid_response);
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
        let ghost c0 = *self;
        let ghost o0 = out@;
        proof {
            Self::lemma_idle(*self, out@);
        }
        if self.closed {
            return Err(());
        }
        proof {
            lemma_tables_open(c0.reqs, c0.unis, c0.rhist@, c0.uhist@, c0.rstate@, c0.uset@);
            lemma_req_get(tv(c0.reqs), c0.rhist@, c0.rstate@, stream_id);
        }
        // `send_response` is the outbound side, not an input call: its costs (this lookup, `end_send`) are uncharged,
        // carryover cat-C15-9b4's (sweep H11).
        let (g, Ghost(_cg)) = tbl_get(&self.reqs, stream_id);
        let (head, send_open, is_head) = match g {
            Some(e) => (e.head, e.send_open, e.is_head),
            None => {
                return Err(());
            },
        };
        if !(head && send_open) {
            return Err(());
        }
        if !check_response(resp, is_head) {
            return Err(());
        }
        //= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
        //# An HTTP implementation MUST NOT send frames or requests that would be
        //# invalid based on its current understanding of the peer's settings.
        if !write_response(stream_id, resp, self.peer_max, out) {
            return Err(());
        }
        let Ghost(_ce) = self.end_send(stream_id);
        proof {
            reveal(one_response);
            let a = added(o0, out@);
            assert(stream_id % 4 == 0);
            assert(a[0] == a.take(1)[0]);
            assert(ctrl_free(a[0]));
            lemma_writes_none(a, 3);
            assert(c0.ctrl@ + Seq::<u8>::empty() =~= c0.ctrl@);
            assert(c0.goaways@.take(c0.goaways@.len() as int) =~= c0.goaways@);
        }
        Ok(())
    }
}

} // verus!
