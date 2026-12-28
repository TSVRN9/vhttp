//! A request h3 reset with H3_REQUEST_REJECTED is one we answered nothing on, then or later (RFC 9114 §4.1.1): an invariant of the glue
//! over what h3 wrote (`emitted`) and heard, and that every call of h3 keeps it. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_ans::{ans_ok, ans_one, emitted_after, ev_bytes, heard_after};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::Turned;
use crate::recv_stream::*;
use crate::streams::*;
use h3::api::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_glue::{h3_head_ok, h3_send_step};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_own::*;
use h3::api_spec::h3_step::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_unsaid::*;
use h3::api_spec::h3_view::SpecH3;
use h3::api_spec::h3_vocab::*;
use h3::conn::*;

verus! {

/// `t` after a call of h3 for stream `id` whose outputs are `o`.
#[verifier::opaque]
pub open spec fn turned_next(t: Turned, o: Seq<SpecOutput>, id: u64) -> Turned {
    Turned { rejected: if h3_rejects(o, id) { t.rejected.insert(id) } else { t.rejected }, ..t }
}

/// The stream of a rejection among `o` is remembered.
pub proof fn lemma_turned_has(t: Turned, o: Seq<SpecOutput>, id: u64, i: int)
    requires
        0 <= i < o.len(),
        out_rejects(o[i], id),
    ensures
        turned_next(t, o, id).rejected.contains(id),
{
    reveal(turned_next);
}

/// What was turned away stays so.
pub proof fn lemma_turned_more(t: Turned, o: Seq<SpecOutput>, id: u64)
    ensures
        turned_next(t, o, id).by == t.by,
        t.rejected.subset_of(turned_next(t, o, id).rejected),
{
    reveal(turned_next);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// Request stream `x`, which h3 rejected, with `em` the bytes h3 wrote on it and `hd` those it was fed: nothing was written, and nothing
/// will be, since h3's sending part of it is closed, and h3 takes it for a new request no more (it is past our GOAWAY, or was fed).
pub open spec fn unsaid_one(h: SpecH3, em: Seq<u8>, hd: Seq<u8>, x: u64) -> bool {
    &&& x % 4 == 0
    &&& em.len() == 0
    &&& h.v_closed() || {
        &&& h.v_req_known(x) ==> !h.v_req_state(x)->0.send_open
        &&& v_rejected_id(h, x) || hd.len() > 0
    }
}

/// `unsaid_one` of every request stream h3 rejected.
#[verifier::opaque]
pub open spec fn unsaid_ok(h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, rejected: ISet<u64>) -> bool {
    forall|x: u64| #[trigger] rejected.contains(x) ==> unsaid_one(h, em(x), hd(x), x)
}

/// None rejected yet.
pub proof fn lemma_unsaid_init(h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>)
    ensures
        unsaid_ok(h, em, hd, ISet::empty()),
{
    reveal(unsaid_ok);
}

/// A call on stream `id` that keeps `unsaid_one` of it keeps every stream's.
pub proof fn lemma_unsaid_step(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    em1: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    hd1: spec_fn(u64) -> Seq<u8>,
    id: u64,
    rj: ISet<u64>,
    rj1: ISet<u64>,
)
    requires
        unsaid_ok(h0, em, hd, rj),
        v_frame(h0, h1, Some(id)),
        h0.v_closed() ==> h1.v_closed(),
        h1.v_goaways() == h0.v_goaways(),
        forall|x: u64| x % 4 == 0 && x != id ==> #[trigger] em1(x) == em(x),
        forall|x: u64| x % 4 == 0 && x != id ==> #[trigger] hd1(x) == hd(x),
        forall|x: u64| #[trigger] rj1.contains(x) && x != id ==> rj.contains(x),
        rj1.contains(id) ==> unsaid_one(h1, em1(id), hd1(id), id),
    ensures
        unsaid_ok(h1, em1, hd1, rj1),
{
    reveal(unsaid_ok);
    assert forall|x: u64| #[trigger] rj1.contains(x) implies unsaid_one(h1, em1(x), hd1(x), x) by {
        if x != id {
            assert(rj.contains(x));
            assert(em1(x) == em(x) && hd1(x) == hd(x));
            assert(h1.v_req_state(x) == h0.v_req_state(x));
        }
    }
}

/// `start` and `shutdown`: writes on our control stream only, no request stream touched; a GOAWAY takes nothing back.
pub proof fn lemma_unsaid_frame(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    o: Seq<SpecOutput>,
    id: u64,
    rj: ISet<u64>,
)
    requires
        unsaid_ok(h0, em, hd, rj),
        v_frame(h0, h1, None::<u64>),
        h1.v_closed() == h0.v_closed(),
        h0.v_goaways().len() > 0 ==> h1.v_goaways().len() > 0 && h1.v_goaways().last() <= h0.v_goaways().last(),
        id % 4 != 0,
        h3_writes_only(o, id),
    ensures
        unsaid_ok(h1, emitted_after(em, o), hd, rj),
{
    reveal(unsaid_ok);
    assert forall|x: u64| #[trigger] rj.contains(x) implies unsaid_one(h1, emitted_after(em, o)(x), hd(x), x) by {
        lemma_writes_other(o, id, x);
        assert(h1.v_req_state(x) == h0.v_req_state(x));
    }
}

/// An event h3 is not fed, or h3 closed.
pub proof fn lemma_unsaid_heard(h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, hd1: spec_fn(u64) -> Seq<u8>, rj: ISet<u64>)
    requires
        unsaid_ok(h, em, hd, rj),
        forall|x: u64| (#[trigger] hd1(x)).len() >= hd(x).len(),
    ensures
        unsaid_ok(h, em, hd1, rj),
{
    reveal(unsaid_ok);
    assert forall|x: u64| #[trigger] rj.contains(x) implies unsaid_one(h, em(x), hd1(x), x) by {
        assert(hd1(x).len() >= hd(x).len());
    }
}

/// h3 closed.
pub proof fn lemma_unsaid_closed(h0: SpecH3, h1: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, rj: ISet<u64>)
    requires
        unsaid_ok(h0, em, hd, rj),
        h1.v_closed(),
    ensures
        unsaid_ok(h1, em, hd, rj),
{
    reveal(unsaid_ok);
}

/// A call for stream `id` writes on no other, nor does its event tell of another.
proof fn lemma_elsewhere(em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, o: Seq<SpecOutput>, e: SpecStreamEvent, id: u64)
    requires
        h3_writes_only(o, id),
        e matches SpecStreamEvent::Data { id: i, .. } ==> i == id,
    ensures
        forall|x: u64| x != id ==> #[trigger] emitted_after(em, o)(x) == em(x),
        forall|x: u64| x != id ==> #[trigger] heard_after(hd, e)(x) == hd(x),
{
    crate::h3s_ans::lemma_emitted_only(em, o, id);
    assert forall|x: u64| x != id implies #[trigger] heard_after(hd, e)(x) == hd(x) by {
        assert(hd(x) + ev_bytes(e, x) =~= hd(x));
    }
}

/// The stream of the batch's first event: nothing was written on it if h3 does not track it (nor was it fed), or may still answer it.
proof fn lemma_first_unsaid(c: SpecConn, h: SpecH3, es: Option<Streams>, rest: Seq<SpecStreamEvent>, em: Seq<u8>, hd: Seq<u8>, id: u64)
    requires
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
        !h.v_closed(),
        ans_one(c, h, es, rest, em, hd, id),
    ensures
        !h.v_req_known(id) ==> em.len() == 0 && hd.len() == 0,
        h.v_req_known(id) && h.v_req_state(id)->0.send_open && !h.v_req_state(id)->0.resp_open ==> em.len() == 0,
        h.v_req_receiving(id) ==> h.v_req_hist(id).0 == hd,
{
    crate::h3s_ans::lemma_first_of(rest, id);
}

/// `on_stream_data` on the batch's first event.
pub proof fn lemma_unsaid_data(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<h3::conn::Output>,
    t: Turned,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        !h0.v_closed(),
        h3_head_ok(h0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
        ans_ok(c, h0, es, rest, em, hd),
        unsaid_ok(h0, em, hd, t.rejected),
    ensures
        unsaid_ok(h1, emitted_after(em, outs_view(o1)), heard_after(hd, rest[0]), turned_next(t, outs_view(o1), id).rejected),
{
    hide(h3_writes_new);
    hide(h3_writes_only);
    hide(h3_step_on_stream_data);
    hide(h3_head_ok);
    hide(ans_one);
    lemma_data_goaways(h0, h1, id, data, fin, o1);
    let o = outs_view(o1);
    let em1 = emitted_after(em, o);
    let hd1 = heard_after(hd, rest[0]);
    let rj1 = turned_next(t, o, id).rejected;
    reveal(turned_next);
    lemma_elsewhere(em, hd, o, rest[0], id);
    if id % 4 != 0 {
        lemma_rejects_none(h0, h1, id, data, fin, o1);
        reveal(unsaid_ok);
    } else if rj1.contains(id) {
        assert(ans_one(c, h0, es, rest, em(id), hd(id), id)) by {
            reveal(ans_ok);
        }
        assert(t.rejected.contains(id) ==> unsaid_one(h0, em(id), hd(id), id)) by {
            reveal(unsaid_ok);
        }
        lemma_unsaid_fed(c, h0, h1, es, rest, em(id), hd(id), id, data, fin, o1, t.rejected.contains(id));
    }
    lemma_unsaid_step(h0, h1, em, em1, hd, hd1, id, t.rejected, rj1);
}

/// `lemma_unsaid_data` on the stream fed.
proof fn lemma_unsaid_fed(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    em: Seq<u8>,
    hd: Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<h3::conn::Output>,
    before: bool,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        id % 4 == 0,
        !h0.v_closed(),
        h3_head_ok(h0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        ans_one(c, h0, es, rest, em, hd, id),
        before ==> unsaid_one(h0, em, hd, id),
        before || h3_rejects(outs_view(o1), id),
    ensures
        unsaid_one(h1, em + writes_on(outs_view(o1), id), hd + data, id),
{
    hide(own_answer);
    hide(h3_step_on_stream_data);
    hide(h3_writes_new);
    hide(h3_head_ok);
    hide(ans_one);
    let o = outs_view(o1);
    lemma_first_unsaid(c, h0, es, rest, em, hd, id);
    assert(Seq::<u8>::empty() + data =~= data);
    if h3_rejects(o, id) {
        lemma_rejects_data(h0, h1, id, data, fin, o1);
    } else {
        lemma_own_on_stream_data(h0, h1, id, data, fin, o1);
        lemma_shut_data(h0, h1, id, data, fin, o1);
    }
    lemma_data_goaways(h0, h1, id, data, fin, o1);
}

proof fn lemma_data_goaways(h0: SpecH3, h1: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<h3::conn::Output>)
    requires
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
    ensures
        h1.v_goaways() == h0.v_goaways(),
        v_frame(h0, h1, Some(id)),
{
}

/// Data on a request stream h3 may write no more, or past our GOAWAY, leaves it so.
proof fn lemma_shut_data(h0: SpecH3, h1: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<h3::conn::Output>)
    requires
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        !h0.v_closed(),
        id % 4 == 0,
        if h0.v_req_known(id) { !h0.v_req_state(id)->0.send_open } else { v_rejected_id(h0, id) },
    ensures
        !h1.v_closed() && h1.v_req_known(id) ==> !h1.v_req_state(id)->0.send_open,
{
}

/// `on_stream_reset`, which forgets the stream, and `on_stop_sending`, which closes our sending part of it: nothing is written.
pub proof fn lemma_unsaid_shut(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    e: SpecStreamEvent,
    id: u64,
    code: u64,
    unread: bool,
    o1: Seq<h3::conn::Output>,
    t: Turned,
)
    requires
        !h0.v_closed(),
        e == (SpecStreamEvent::Reset { id, code }) && h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1)
            || e == (SpecStreamEvent::StopSending { id, code }) && h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        unsaid_ok(h0, em, hd, t.rejected),
    ensures
        unsaid_ok(h1, emitted_after(em, outs_view(o1)), heard_after(hd, e), t.rejected),
{
    let o = outs_view(o1);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    let em1 = emitted_after(em, o);
    let hd1 = heard_after(hd, e);
    assert(h3::api_spec::h3_wtgt::no_w(o));
    assert forall|x: u64| #[trigger] em1(x) == em(x) by {
        lemma_no_w_none(o, x);
        assert(em1(x) =~= em(x));
    }
    assert forall|x: u64| #[trigger] hd1(x) == hd(x) by {
        assert(hd1(x) =~= hd(x));
    }
    assert(t.rejected.contains(id) ==> unsaid_one(h1, em1(id), hd1(id), id)) by {
        reveal(unsaid_ok);
        assert(t.rejected.contains(id) ==> unsaid_one(h0, em(id), hd(id), id));
    }
    lemma_unsaid_step(h0, h1, em, em1, hd, hd1, id, t.rejected, t.rejected);
}

/// `send_response`, `send_body` and `on_stop_sending` for a cancel: h3 writes only a stream our sending part of which is open.
pub proof fn lemma_unsaid_send(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    o: Seq<SpecOutput>,
    id: u64,
    rj: ISet<u64>,
)
    requires
        unsaid_ok(h0, em, hd, rj),
        h3_send_step(h0, h1, id),
        h1.v_goaways() == h0.v_goaways(),
        h3_writes_only(o, id),
        writes_on(o, id).len() > 0 ==> !h0.v_closed() && h0.v_req_known(id) && h0.v_req_state(id)->0.send_open,
    ensures
        unsaid_ok(h1, emitted_after(em, o), hd, rj),
{
    let em1 = emitted_after(em, o);
    assert forall|x: u64| x % 4 == 0 && x != id implies #[trigger] em1(x) == em(x) by {
        lemma_writes_other(o, id, x);
        assert(em1(x) =~= em(x));
    }
    assert(rj.contains(id) ==> unsaid_one(h1, em1(id), hd(id), id)) by {
        reveal(unsaid_ok);
        assert(rj.contains(id) ==> unsaid_one(h0, em(id), hd(id), id));
    }
    lemma_unsaid_step(h0, h1, em, em1, hd, hd, id, rj, rj);
}

} // verus!
