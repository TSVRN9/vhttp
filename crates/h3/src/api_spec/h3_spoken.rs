//! A request stream h3 has written on: h3 writes no second response there, and none after its FIN (RFC 9114 §4.1: one
//! final response per request). The glue's sent-bytes invariant (master clause A) reads h3's states only through
//! `h3_spoken` and `h3_over`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use super::h3_codes::lemma_added_empty;
#[allow(unused_imports)]
use super::h3_glue::*;
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[allow(unused_imports)]
use super::h3_wtgt::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api::{h3_inv, h3_quiet, h3_writes_new, h3_writes_only, h3_written};
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::{self, *};

verus! {

/// Request stream `x`, if h3 tracks it, is owed no first response: it is not answerable, and it is no longer received or
/// its request was handed to the application.
pub open spec fn h3_spoken(v: SpecH3, x: u64) -> bool {
    v.v_req_state(x) matches Some(s) ==> !v.v_req_answerable(x) && (!s.receiving || s.head || s.resp_open)
}

/// Request stream `x`, if h3 tracks it, has its sending part closed: no response byte follows.
pub open spec fn h3_over(v: SpecH3, x: u64) -> bool {
    v.v_req_state(x) matches Some(s) ==> !s.send_open
}

/// One h3 call keeps both of every stream it already tracked, while h3 stays open.
pub open spec fn h3_spoken_kept(old: SpecH3, new: SpecH3) -> bool {
    &&& forall|y: u64| old.v_req_known(y) && h3_spoken(old, y) && !new.v_closed() ==> #[trigger] h3_spoken(new, y)
    &&& forall|y: u64| old.v_req_known(y) && h3_over(old, y) && !new.v_closed() ==> #[trigger] h3_over(new, y)
}

/// Every write of `o` ends the response on a stream not spoken on before (h3's own answers).
pub open spec fn h3_answers(old: SpecH3, new: SpecH3, o: Seq<SpecOutput>) -> bool {
    forall|i: int|
        0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite ==> {
            let x = o[i]->StreamWrite_stream_id;
            &&& !(old.v_req_known(x) && h3_spoken(old, x))
            &&& new.v_closed() || (h3_spoken(new, x) && h3_over(new, x))
        }
}

/// A call that moves no request stream but by `v_frame` with none.
pub proof fn lemma_spoken_frame(old: SpecH3, new: SpecH3)
    requires
        v_frame(old, new, None),
    ensures
        h3_spoken_kept(old, new),
{
    assert forall|y: u64| #[trigger] new.v_req_state(y) == old.v_req_state(y) by {}
    assert forall|y: u64| old.v_req_known(y) && h3_spoken(old, y) && !new.v_closed() implies #[trigger] h3_spoken(new, y) by {
        assert(new.v_req_state(y) == old.v_req_state(y));
    }
    assert forall|y: u64| old.v_req_known(y) && h3_over(old, y) && !new.v_closed() implies #[trigger] h3_over(new, y) by {
        assert(new.v_req_state(y) == old.v_req_state(y));
    }
}

/// `h3_spoken_kept` from stream `id`'s own part and the frame.
proof fn lemma_spoken_one(old: SpecH3, new: SpecH3, id: u64)
    requires
        v_frame(old, new, Some(id)),
        old.v_req_known(id) && h3_spoken(old, id) && !new.v_closed() ==> h3_spoken(new, id),
        old.v_req_known(id) && h3_over(old, id) && !new.v_closed() ==> h3_over(new, id),
    ensures
        h3_spoken_kept(old, new),
{
    assert forall|y: u64| old.v_req_known(y) && h3_spoken(old, y) && !new.v_closed() implies #[trigger] h3_spoken(new, y) by {
        if y != id {
            assert(new.v_req_state(y) == old.v_req_state(y));
        }
    }
    assert forall|y: u64| old.v_req_known(y) && h3_over(old, y) && !new.v_closed() implies #[trigger] h3_over(new, y) by {
        if y != id {
            assert(new.v_req_state(y) == old.v_req_state(y));
        }
    }
}

/// `on_stream_data`.
pub proof fn lemma_spoken_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        !old.v_closed(),
        h3_head_ok(old),
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_inv(new),
    ensures
        h3_spoken_kept(old, new),
        id % 4 == 0 ==> h3_answers(old, new, outs_view(o1)),
{
    lemma_added_empty(o1);
    let a = outs_view(o1);
    lemma_wnew_on_stream_data(old, new, id, data, fin, o1);
    if new.v_closed() {
        assert forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite implies {
            let x = a[i]->StreamWrite_stream_id;
            !(old.v_req_known(x) && h3_spoken(old, x))
        } by {
            assert(!h3_quiet(old, a[i]->StreamWrite_stream_id));
        }
        return;
    }
    if id % 4 != 0 {
        assert(!new.v_req_known(id));
        lemma_spoken_one(old, new, id);
        return;
    }
    assert(v_req_call(old, new, id, data, fin, a));
    let fed = old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id));
    if fed {
        assert(v_req_fed(old, new, id, data, fin, a));
        let hh = new.v_req_hist(id);
        let s0 = v_state_before(old, id);
        let t0 = if old.v_req_receiving(id) { old.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
        let cx = Ctx { fin, peer: old.v_peer_max_field_section(), send_open: s0.send_open };
        lemma_req_outs_w(id, fed_ne(old, new, id), t0, req_err(hh.0, fin), cx, a);
        assert forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is StreamWrite implies {
            let x = a[i]->StreamWrite_stream_id;
            &&& !(old.v_req_known(x) && h3_spoken(old, x))
            &&& h3_spoken(new, x) && h3_over(new, x)
        } by {
            assert(a[i]->StreamWrite_stream_id == id);
            assert(!no_w(a));
            assert(!h3_quiet(old, id));
        }
    } else if old.v_req_known(id) {
        assert(a.len() == 0);
    } else {
        assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is StreamWrite) by {
            let s = stop_outs(id, H3_REQUEST_REJECTED, fin);
            if i > 0 {
                assert(a[i] == s[i - 1]);
            }
        }
    }
    lemma_spoken_one(old, new, id);
}

/// `on_stream_reset`.
pub proof fn lemma_spoken_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        !old.v_closed(),
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
        h3_inv(new),
    ensures
        h3_spoken_kept(old, new),
{
    if !new.v_closed() {
        if id % 4 != 0 {
            assert(!new.v_req_known(id));
        }
    }
    lemma_spoken_one(old, new, id);
}

/// `on_stop_sending`.
pub proof fn lemma_spoken_stop(old: SpecH3, new: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        !old.v_closed(),
        h3_step_on_stop_sending(old, new, id, code, Seq::empty(), o1),
    ensures
        h3_spoken_kept(old, new),
{
    lemma_added_empty(o1);
    if id == 3 {
        assert(outs_view(o1)[0] is CloseConnection);
    }
    lemma_spoken_one(old, new, id);
}

/// `send_response` and `send_body`: the stream they wrote on was open for a response, and is spoken on after.
pub proof fn lemma_spoken_send(old: SpecH3, new: SpecH3, id: u64)
    requires
        !old.v_closed(),
        h3_send_step(old, new, id),
    ensures
        h3_spoken_kept(old, new),
{
    lemma_spoken_one(old, new, id);
}

} // verus!
