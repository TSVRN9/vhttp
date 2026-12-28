//! A request stream h3 has written nothing on: h3 still owes it an answer, or its bytes ask for none yet
//! (`h3_silent`), and the call after which neither holds resets it. Spec and proof only.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use super::h3_heads::lemma_head_in;
#[allow(unused_imports)]
use super::h3_own::*;
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use super::h3_wtgt::{lemma_concat_heads, lemma_has_head};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api::h3_has_head;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::req_head::*;
#[allow(unused_imports)]
use crate::request::*;

verus! {

/// h3 tracks request stream `id`, may still write on it, and either handed its request out or the bytes it delivered
/// ask for no answer yet: neither a request nor a status h3 answers itself.
pub open spec fn h3_silent(v: SpecH3, id: u64) -> bool {
    &&& v.v_req_known(id)
    &&& v.v_req_state(id)->0.send_open
    &&& v.v_req_state(id)->0.head || (v.v_req_receiving(id) && h3_unasked(v.v_req_hist(id)))
}

/// The history of a request stream holds no head, and its bytes ask for no answer.
pub open spec fn h3_unasked(h: (Seq<u8>, Seq<SpecReqEvent>, Seq<(Seq<u8>, Seq<u8>)>)) -> bool {
    &&& !h3_has_head(h.1)
    &&& rfc_request_head(h.0) is None
    &&& rfc_own_status(h.0) is None
}

/// `o` resets request stream `id`.
pub open spec fn h3_resets(o: Seq<SpecOutput>, id: u64) -> bool {
    exists|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is ResetStream && o[i]->ResetStream_stream_id == id
}

/// `o` closes the connection.
pub open spec fn h3_shuts(o: Seq<SpecOutput>) -> bool {
    exists|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is CloseConnection
}

/// `o` writes on request stream `id`.
pub open spec fn h3_says(o: Seq<SpecOutput>, id: u64) -> bool {
    exists|i: int|
        0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite && o[i]->StreamWrite_stream_id == id
            && o[i]->StreamWrite_data.len() > 0
}

/// `o` settles stream `id`: an answer on it, its reset, or the connection's close.
pub open spec fn h3_settles(o: Seq<SpecOutput>, id: u64) -> bool {
    h3_says(o, id) || h3_resets(o, id) || h3_shuts(o)
}

/// A write with bytes is bytes written.
proof fn lemma_says_writes(o: Seq<SpecOutput>, id: u64)
    requires
        h3_says(o, id),
    ensures
        writes_on(o, id).len() > 0,
    decreases o.len(),
{
    let i = choose|i: int|
        0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite && o[i]->StreamWrite_stream_id == id
            && o[i]->StreamWrite_data.len() > 0;
    if i < o.len() - 1 {
        assert(o.drop_last()[i] == o[i]);
        lemma_says_writes(o.drop_last(), id);
    }
}

/// The outputs after the first settle the stream, so all of them do.
proof fn lemma_settles_tail(o: Seq<SpecOutput>, id: u64)
    requires
        o.len() > 0,
        h3_settles(o.skip(1), id),
    ensures
        h3_settles(o, id),
{
    let t = o.skip(1);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] t[i] == o[i + 1] by {}
    if h3_says(t, id) {
        let i = choose|i: int|
            0 <= i < t.len() && (#[trigger] t[i]) is StreamWrite && t[i]->StreamWrite_stream_id == id
                && t[i]->StreamWrite_data.len() > 0;
        assert(o[i + 1] is StreamWrite);
    } else if h3_resets(t, id) {
        let i = choose|i: int| 0 <= i < t.len() && (#[trigger] t[i]) is ResetStream && t[i]->ResetStream_stream_id == id;
        assert(o[i + 1] is ResetStream);
    } else {
        let i = choose|i: int| 0 <= i < t.len() && (#[trigger] t[i]) is CloseConnection;
        assert(o[i + 1] is CloseConnection);
    }
}

/// While our sending part is open, a request h3 answers itself is answered, or reset.
proof fn lemma_answered_settles(id: u64, status: u16, cx: Ctx, o: Seq<SpecOutput>)
    requires
        answered_outs(id, status, cx, o),
        cx.send_open,
    ensures
        h3_settles(o, id),
{
    if fits_peer(cx.peer, fields_size(resp_fields(empty_response(status)))) {
        assert(o.take(1)[0] == o[0]);
        lemma_wire_says(o[0]->StreamWrite_data, empty_response(status));
        assert(o[0] is StreamWrite);
    } else {
        assert(o[0] is ResetStream);
    }
}

/// While our sending part is open, an error and a head h3 does not hand out both settle the stream.
proof fn lemma_outs_settle(
    id: u64,
    evs: Seq<SpecReqEvent>,
    tr: Seq<(Seq<u8>, Seq<u8>)>,
    err: Option<ReqError>,
    cx: Ctx,
    o: Seq<SpecOutput>,
)
    requires
        req_outs(id, evs, tr, err, cx, o),
        cx.send_open,
        err is Some || !no_internal(evs),
    ensures
        h3_settles(o, id),
    decreases evs.len(),
{
    hide(answered_outs);
    if evs.len() == 0 {
        match err->0 {
            ReqError::Connection(c) => {
                assert(o[0] is CloseConnection);
            },
            ReqError::Stream(c) => {
                assert(o[0] is ResetStream);
            },
            ReqError::HeadTooLarge => {
                lemma_answered_settles(id, 431, cx, o);
            },
        }
    } else {
        let t = evs.skip(1);
        if !internal_head(evs[0]) && !no_internal(evs) {
            let k = choose|k: int| 0 <= k < evs.len() && internal_head(#[trigger] evs[k]);
            assert(t[k - 1] == evs[k]);
        }
        match evs[0] {
            SpecReqEvent::Head(SpecRequestHead::Connect { .. }) => lemma_answered_settles(id, 501, cx, o),
            SpecReqEvent::Head(SpecRequestHead::Request(r)) => if !http_scheme(r.scheme) {
                lemma_answered_settles(id, 421, cx, o);
            } else {
                lemma_outs_settle(id, t, tr, err, cx, o.skip(1));
                lemma_settles_tail(o, id);
            },
            SpecReqEvent::BodyBytes(_) => {
                lemma_outs_settle(id, t, tr, err, cx, o.skip(1));
                lemma_settles_tail(o, id);
            },
            SpecReqEvent::Trailers(x) => lemma_outs_settle(id, t, x, err, cx, o),
            SpecReqEvent::End => {
                lemma_outs_settle(id, t, Seq::empty(), err, cx, o.skip(1));
                lemma_settles_tail(o, id);
            },
        }
    }
}

/// A head h3 does not answer itself is handed out.
proof fn lemma_outs_hand(
    id: u64,
    evs: Seq<SpecReqEvent>,
    tr: Seq<(Seq<u8>, Seq<u8>)>,
    err: Option<ReqError>,
    cx: Ctx,
    o: Seq<SpecOutput>,
)
    requires
        req_outs(id, evs, tr, err, cx, o),
        no_internal(evs),
        h3_has_head(evs),
    ensures
        has_request(o),
    decreases evs.len(),
{
    hide(answered_outs);
    hide(err_outs);
    let t = evs.skip(1);
    assert(!internal_head(evs[0]));
    if evs[0] is Head {
        assert(o[0] is Request);
    } else {
        let k = choose|k: int| 0 <= k < evs.len() && (#[trigger] evs[k]) is Head;
        assert(t[k - 1] == evs[k]);
        assert forall|i: int| 0 <= i < t.len() implies !internal_head(#[trigger] t[i]) by {
            assert(t[i] == evs[i + 1]);
        }
        match evs[0] {
            SpecReqEvent::Trailers(x) => lemma_outs_hand(id, t, x, err, cx, o),
            _ => {
                let tr1 = if evs[0] is End { Seq::<(Seq<u8>, Seq<u8>)>::empty() } else { tr };
                lemma_outs_hand(id, t, tr1, err, cx, o.skip(1));
                let j = choose|j: int| 0 <= j < o.skip(1).len() && (#[trigger] o.skip(1)[j]) is Request;
                assert(o[j + 1] == o.skip(1)[j]);
            },
        }
    }
}

/// A stream that ended with no error had a header section, which is its first event.
proof fn lemma_ended_head(b: Seq<u8>)
    ensures
        rfc_request_stream(b, true).1 is None ==> h3_has_head(rfc_request_stream(b, true).0),
    decreases b.len(),
{
    hide(rfc_headers);
    let none = Seq::<SpecReqEvent>::empty();
    let ph = Phase::AwaitHeaders;
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is None && ty != FRAME_DATA && p.len() >= len {
            if ty == FRAME_HEADERS {
                if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                    assert(ev is Head) by {
                        reveal(rfc_headers);
                    }
                    lemma_first_event(p.skip(len as int), ph2, none.push(ev), true);
                    assert(rfc_request_stream(b, true).0[0] is Head);
                }
            } else {
                lemma_ended_head(p.skip(len as int));
            }
        }
    }
}

/// Events with no head among them ask for no answer, unless the header section is too large.
proof fn lemma_unasked(b: Seq<u8>, ev: Seq<SpecReqEvent>)
    requires
        concat_bodies(ev) == rfc_request_stream(b, false).0,
        rfc_request_stream(b, false).1 is None,
        !h3_has_head(ev),
    ensures
        rfc_request_head(b) is None,
        rfc_own_status(b) is None,
{
    reveal(rfc_request_head);
    reveal(rfc_own_status);
    lemma_concat_heads(ev);
    lemma_has_head(ev);
    let s = rfc_request_stream(b, false).0;
    lemma_has_head(s);
    if s.len() > 0 {
        assert(!(s[0] is Head));
    }
}

/// A call that fed the machine and left the stream received, with no head handed out: its bytes ask for no answer yet.
pub(super) proof fn lemma_unasked_fed(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        v_req_fed(old, new, id, data, fin, o),
        !new.v_closed(),
        old.v_req_receiving(id) && !old.v_req_state(id)->0.head ==> h3_unasked(old.v_req_hist(id)),
        new.v_req_receiving(id),
        !new.v_req_state(id)->0.head,
    ensures
        h3_unasked(new.v_req_hist(id)),
{
    hide(rfc_req);
    hide(req_outs);
    hide(push_all);
    let h = new.v_req_hist(id);
    let e0 = if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
    let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
    let s0 = v_state_before(old, id);
    let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: s0.send_open };
    let ne = h.1.skip(e0.len() as int);
    assert(!s0.head && !has_request(o) && !fin && no_internal(ne));
    assert(!h3_has_head(h.1)) by {
        if h3_has_head(h.1) {
            let k = choose|k: int| 0 <= k < h.1.len() && (#[trigger] h.1[k]) is Head;
            if k < e0.len() {
                assert(e0[k] == h.1.take(e0.len() as int)[k]);
            } else {
                assert(ne[k - e0.len()] == h.1[k]);
                lemma_outs_hand(id, ne, t0, req_err(h.0, fin), cx, o);
            }
        }
    }
    lemma_unasked(h.0, h.1);
}

/// A call that fed the machine of a stream h3 may still write: nothing owed yet, or handed out, or settled.
proof fn lemma_silent_fed(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        v_req_fed(old, new, id, data, fin, o),
        !new.v_closed(),
        old.v_req_receiving(id) ==> h3_silent(old, id),
        !h3_settles(o, id) || new.v_req_known(id) && new.v_req_state(id)->0.send_open,
        old.v_req_receiving(id) || !old.v_req_known(id),
    ensures
        h3_silent(new, id),
{
    hide(rfc_req);
    hide(req_outs);
    hide(push_all);
    let h = new.v_req_hist(id);
    let e0 = if old.v_req_receiving(id) { old.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
    let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
    let s0 = v_state_before(old, id);
    let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: s0.send_open };
    let ne = h.1.skip(e0.len() as int);
    let err = req_err(h.0, fin);
    assert(s0.send_open);
    if (err is Some || !no_internal(ne)) && !(new.v_req_known(id) && new.v_req_state(id)->0.send_open) {
        lemma_outs_settle(id, ne, t0, err, cx, o);
    }
    if !(s0.head || has_request(o)) {
        assert(!h3_has_head(h.1)) by {
            if h3_has_head(h.1) {
                let k = choose|k: int| 0 <= k < h.1.len() && (#[trigger] h.1[k]) is Head;
                if k < e0.len() {
                    assert(e0[k] == h.1.take(e0.len() as int)[k]);
                } else {
                    assert(ne[k - e0.len()] == h.1[k]);
                    lemma_outs_hand(id, ne, t0, err, cx, o);
                }
            }
        }
        if fin {
            lemma_ended_head(h.0);
            lemma_concat_heads(h.1);
            lemma_has_head(h.1);
            lemma_has_head(rfc_request_stream(h.0, true).0);
        } else {
            lemma_unasked(h.0, h.1);
        }
    }
}

/// `on_stream_data` on a request stream h3 owes or is owed (or does not know): it stays so, or the call settles it.
#[verifier::spinoff_prover]
pub proof fn lemma_silent_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        !old.v_closed(),
        !new.v_closed(),
        id % 4 == 0,
        old.v_req_known(id) ==> h3_silent(old, id),
        old.v_req_known(id) ==> !(old.v_req_state(id)->0.fin_seen && !old.v_req_state(id)->0.send_open),
        writes_on(outs_view(o1), id).len() == 0,
        !h3_resets(outs_view(o1), id),
    ensures
        h3_silent(new, id),
{
    hide(v_req_fed);
    let o = outs_view(o1);
    super::h3_codes::lemma_added_empty(o1);
    assert(!h3_shuts(o)) by {
        if h3_shuts(o) {
            let i = choose|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is CloseConnection;
            assert(outs_ok(o, false));
        }
    }
    if h3_says(o, id) {
        lemma_says_writes(o, id);
    }
    assert(v_req_call(old, new, id, data, fin, o));
    if !old.v_req_known(id) && v_rejected_id(old, id) {
        assert(o[0] is ResetStream);
    } else if old.v_req_known(id) && !old.v_req_receiving(id) {
        assert(old.v_req_respondable(id));
        assert(new.v_req_respondable(id));
    } else {
        lemma_silent_fed(old, new, id, data, fin, o);
    }
}

/// While h3 may still answer request stream `id`, it owes an answer or is owed the rest of the request: `on_stream_data` keeps it.
#[verifier::spinoff_prover]
pub proof fn lemma_open_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        !old.v_closed(),
        !new.v_closed(),
        id % 4 == 0,
        old.v_req_known(id) && old.v_req_state(id)->0.send_open ==> h3_silent(old, id),
    ensures
        new.v_req_known(id) && new.v_req_state(id)->0.send_open ==> h3_silent(new, id),
{
    hide(v_req_fed);
    let o = outs_view(o1);
    super::h3_codes::lemma_added_empty(o1);
    assert(v_req_call(old, new, id, data, fin, o));
    if new.v_req_known(id) && new.v_req_state(id)->0.send_open {
        if !old.v_req_known(id) && v_rejected_id(old, id) {
        } else if old.v_req_known(id) && !old.v_req_receiving(id) {
        } else {
            assert(v_state_before(old, id).send_open) by {
                reveal(v_req_fed);
            }
            lemma_silent_fed(old, new, id, data, fin, o);
        }
    }
}

/// `on_stream_reset` on a request stream h3 owes or is owed: h3 resets it.
pub proof fn lemma_silent_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
        !old.v_closed(),
        id % 4 == 0,
        h3_silent(old, id),
    ensures
        h3_resets(outs_view(o1), id),
{
    super::h3_codes::lemma_added_empty(o1);
    assert(outs_view(o1)[0] is ResetStream);
}

} // verus!
