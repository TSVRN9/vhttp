//! `send_response`.
use super::*;
use byteq::budget::{tick, Budget};
// A spec fn: erased from a plain (non-Verus) build, so imported only where ghost code is kept.
#[cfg(verus_keep_ghost)]
use crate::api::{allowed_h3_response_err, h3_resp_too_long};

verus! {

impl LegacyH3Conn {
    pub open spec fn send_response_ensures(old: LegacyH3Conn, new: LegacyH3Conn, stream_id: u64, resp: &Response, old_out: Vec<Output>, new_out: Vec<Output>, r: Result<(), ()>) -> bool {
            &&& step(old, new, old_out@, new_out@)
            &&& new.goaways() == old.goaways()
            &&& new.closed() == old.closed()
            &&& new.peer_max_field_section() == old.peer_max_field_section()
            &&& frame(old, new, Some(stream_id))
            &&& new.req_hist(stream_id) == old.req_hist(stream_id)
            &&& new.req_receiving(stream_id) == old.req_receiving(stream_id)
            &&& new.highest_accepted() == old.highest_accepted()
            &&& new.uni_seen() == old.uni_seen()
            &&& r is Ok ==> !old.closed() && old.req_respondable(stream_id) && valid_response(
                resp@,
                old.req_state(stream_id)->0.is_head,
            ) && fits_peer(old.peer_max_field_section(), fields_size(resp_fields(resp@)))
                && one_response(added(old_out@, new_out@), stream_id, resp@) && !new.req_respondable(stream_id)
                && (new.req_known(stream_id) ==> new.req_state(stream_id) == Some(
                ReqState { send_open: false, ..old.req_state(stream_id)->0 },
            ))
            &&& r is Err ==> new_out@ == old_out@ && new.req_state(stream_id) == old.req_state(stream_id)
            &&& old.closed() || !old.req_respondable(stream_id) || !valid_response(
                resp@,
                old.req_state(stream_id)->0.is_head,
            ) ==> r is Err
    }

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
            Self::send_response_ensures(*old(self), *final(self), stream_id, resp, *old(out), *final(out), r),
            r is Err ==> allowed_h3_response_err(old(self).spec_h3(), stream_id, resp@, true),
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
            lemma_view_resp_err(c0, stream_id, resp@);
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
