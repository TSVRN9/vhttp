//! What a GOAWAY promises (RFC 9114 §5.2), as an invariant of the glue: every request stream h3 wrote on is one it accepted,
//! so not past the highest it accepted; so is every one it may still write on; and while no GOAWAY was sent, so is every one
//! it was fed bytes of. A GOAWAY names a request past the highest accepted (`h3::api::h3_ctrl_ok`). Proof only.
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::h3s_ans::{emitted_after, heard_after};
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use h3::api::h3_writes_only;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_own::lemma_writes_other;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::{h3_step_on_stop_sending, h3_step_on_stream_data, h3_step_on_stream_reset};
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::{v_frame, v_rejected_id};
use h3::conn::SpecOutput;
#[cfg(verus_keep_ghost)]
use h3::conn::{outs_view, rejected_outs, writes_on};

verus! {

/// h3 accepted request stream `x`: it is not past the highest it took.
pub open spec fn h3s_accepted(h: SpecH3, x: u64) -> bool {
    h.v_highest_accepted() matches Some(t) && x <= t
}

/// h3 may still write on request stream `x`: it is reading the request, or its sending part is open.
pub open spec fn h3s_live(h: SpecH3, x: u64) -> bool {
    h.v_req_state(x) matches Some(s) && (s.receiving || s.send_open)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# The GOAWAY
//# frame contains an identifier that indicates to the receiver the range
//# of requests or pushes that were or might be processed in this
//# connection.
/// Request stream `x`, with `em` the bytes h3 wrote on it and `hd` those it was fed (module doc).
pub open spec fn top_one(h: SpecH3, em: Seq<u8>, hd: Seq<u8>, x: u64) -> bool {
    &&& em.len() > 0 ==> h3s_accepted(h, x)
    &&& !h.v_closed() && h3s_live(h, x) ==> h3s_accepted(h, x)
    &&& !h.v_closed() && h.v_goaways().len() == 0 && (h.v_req_known(x) || hd.len() > 0) ==> h3s_accepted(h, x)
}

/// `top_one` of every request stream.
#[verifier::opaque]
pub open spec fn tops_ok(h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>) -> bool {
    forall|x: u64| x % 4 == 0 ==> #[trigger] top_one(h, em(x), hd(x), x)
}

/// What a call keeps of what h3 took and promised.
pub open spec fn tops_grew(h0: SpecH3, h1: SpecH3) -> bool {
    &&& h0.v_closed() ==> h1.v_closed()
    &&& h1.v_goaways().len() >= h0.v_goaways().len()
    &&& h0.v_highest_accepted() matches Some(a) ==> (h1.v_highest_accepted() matches Some(b) && a <= b)
}

/// Before any stream.
pub proof fn lemma_tops_init(h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        forall|x: u64| x % 4 == 0 ==> !#[trigger] h.v_req_known(x),
        forall|x: u64| #[trigger] em(x) == Seq::<u8>::empty(),
        forall|x: u64| #[trigger] hd(x) == Seq::<u8>::empty(),
    ensures
        tops_ok(h, em, hd),
{
    reveal(tops_ok);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] top_one(h, em(x), hd(x), x) by {
        assert(!h.v_req_known(x));
        assert(em(x).len() == 0 && hd(x).len() == 0);
    }
}

/// A call on stream `id` that keeps `top_one` of it keeps every stream's.
pub proof fn lemma_tops_step(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    em1: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    hd1: spec_fn(u64) -> Seq<u8>,
    id: Option<u64>,
)
    requires
        tops_ok(h0, em, hd),
        tops_grew(h0, h1),
        v_frame(h0, h1, id),
        forall|x: u64| x % 4 == 0 && id != Some(x) ==> #[trigger] em1(x) == em(x),
        forall|x: u64| x % 4 == 0 && id != Some(x) ==> #[trigger] hd1(x) == hd(x),
        id matches Some(i) ==> i % 4 == 0 ==> top_one(h1, em1(i), hd1(i), i),
    ensures
        tops_ok(h1, em1, hd1),
{
    reveal(tops_ok);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] top_one(h1, em1(x), hd1(x), x) by {
        if id != Some(x) {
            assert(top_one(h0, em(x), hd(x), x));
            assert(em1(x) == em(x) && hd1(x) == hd(x));
            assert(h1.v_req_state(x) == h0.v_req_state(x));
        }
    }
}

/// Closing h3 takes back nothing it accepted.
pub proof fn lemma_tops_closed(h0: SpecH3, h1: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        tops_ok(h0, em, hd),
        h1.v_closed(),
        h1.v_highest_accepted() == h0.v_highest_accepted(),
    ensures
        tops_ok(h1, em, hd),
{
    reveal(tops_ok);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] top_one(h1, em(x), hd(x), x) by {
        assert(top_one(h0, em(x), hd(x), x));
    }
}

/// Outputs with no write leave nothing on `x`.
proof fn lemma_no_writes(o: Seq<SpecOutput>, x: u64)
    requires
        forall|i: int| 0 <= i < o.len() ==> !((#[trigger] o[i]) is StreamWrite),
    ensures
        writes_on(o, x) == Seq::<u8>::empty(),
    decreases o.len(),
{
    if o.len() > 0 {
        let d = o.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !((#[trigger] d[i]) is StreamWrite) by {
            assert(d[i] == o[i]);
        }
        lemma_no_writes(d, x);
        assert(!(o[o.len() - 1] is StreamWrite));
    }
    assert(writes_on(o, x) =~= Seq::<u8>::empty());
}

/// The streams an event on `id` did not write or feed.
proof fn lemma_event_others(em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent, id: u64, o: Seq<SpecOutput>)
    requires
        h3_writes_only(o, id),
        e is Data ==> e->Data_id == id,
    ensures
        forall|x: u64| x != id ==> #[trigger] emitted_after(em, o)(x) == em(x),
        forall|x: u64| x != id ==> #[trigger] heard_after(hd, e)(x) == hd(x),
{
    assert forall|x: u64| x != id implies #[trigger] emitted_after(em, o)(x) == em(x) by {
        lemma_writes_other(o, id, x);
        assert(em(x) + writes_on(o, x) =~= em(x));
    }
    assert forall|x: u64| x != id implies #[trigger] heard_after(hd, e)(x) == hd(x) by {
        assert(heard_after(hd, e)(x) =~= hd(x));
    }
}

/// `on_stream_data`.
#[verifier::spinoff_prover]
pub proof fn lemma_tops_data(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<h3::conn::Output>,
)
    requires
        !h0.v_closed(),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_only(outs_view(o1), id),
        tops_ok(h0, em, hd),
    ensures
        tops_ok(h1, emitted_after(em, outs_view(o1)), heard_after(hd, SpecStreamEvent::Data { id, data, fin })),
{
    hide(h3::conn::req_outs);
    let o = outs_view(o1);
    let e = SpecStreamEvent::Data { id, data, fin };
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    lemma_event_others(em, hd, e, id, o);
    if id % 4 == 0 {
        assert(top_one(h0, em(id), hd(id), id)) by {
            reveal(tops_ok);
        }
        if !h0.v_req_receiving(id) && (h0.v_req_known(id) || v_rejected_id(h0, id)) {
            assert(o == Seq::<SpecOutput>::empty() || o == rejected_outs(id, fin));
            assert forall|i: int| 0 <= i < o.len() implies !((#[trigger] o[i]) is StreamWrite) by {
                assert(o.len() <= 2);
            }
            lemma_no_writes(o, id);
            assert(emitted_after(em, o)(id) =~= em(id));
        }
        assert(top_one(h1, emitted_after(em, o)(id), heard_after(hd, e)(id), id));
    }
    lemma_tops_step(h0, h1, em, emitted_after(em, o), hd, heard_after(hd, e), Some(id));
}

/// `on_stream_reset`.
#[verifier::spinoff_prover]
pub proof fn lemma_tops_reset(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    code: u64, unread: bool,
    o1: Seq<h3::conn::Output>,
)
    requires
        !h0.v_closed(),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
        h3_writes_only(outs_view(o1), id),
        tops_ok(h0, em, hd),
    ensures
        tops_ok(h1, emitted_after(em, outs_view(o1)), heard_after(hd, SpecStreamEvent::Reset { id, code })),
{
    let o = outs_view(o1);
    let e = SpecStreamEvent::Reset { id, code };
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    lemma_event_others(em, hd, e, id, o);
    if id % 4 == 0 {
        assert(top_one(h0, em(id), hd(id), id)) by {
            reveal(tops_ok);
        }
        lemma_no_writes(o, id);
        assert(emitted_after(em, o)(id) =~= em(id));
        assert(heard_after(hd, e)(id) =~= hd(id));
    }
    lemma_tops_step(h0, h1, em, emitted_after(em, o), hd, heard_after(hd, e), Some(id));
}

/// `on_stop_sending`.
#[verifier::spinoff_prover]
pub proof fn lemma_tops_stop(
    h0: SpecH3,
    h1: SpecH3,
    em: spec_fn(u64) -> Seq<u8>,
    hd: spec_fn(u64) -> Seq<u8>,
    id: u64,
    code: u64,
    o1: Seq<h3::conn::Output>,
)
    requires
        !h0.v_closed(),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        h3_writes_only(outs_view(o1), id),
        tops_ok(h0, em, hd),
    ensures
        tops_ok(h1, emitted_after(em, outs_view(o1)), heard_after(hd, SpecStreamEvent::StopSending { id, code })),
{
    let o = outs_view(o1);
    let e = SpecStreamEvent::StopSending { id, code };
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    lemma_event_others(em, hd, e, id, o);
    if id % 4 == 0 {
        assert(top_one(h0, em(id), hd(id), id)) by {
            reveal(tops_ok);
        }
        lemma_no_writes(o, id);
        assert(emitted_after(em, o)(id) =~= em(id));
        assert(heard_after(hd, e)(id) =~= hd(id));
    }
    lemma_tops_step(h0, h1, em, emitted_after(em, o), hd, heard_after(hd, e), Some(id));
}

/// An event h3 is not given: it is closed, or the event carries no bytes.
pub proof fn lemma_tops_skip(h: SpecH3, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, e: SpecStreamEvent)
    requires
        h.v_closed() || !(e is Data),
        tops_ok(h, em, hd),
    ensures
        tops_ok(h, em, heard_after(hd, e)),
{
    reveal(tops_ok);
    let hd1 = heard_after(hd, e);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] top_one(h, em(x), hd1(x), x) by {
        assert(top_one(h, em(x), hd(x), x));
        if !(e is Data) {
            assert(hd1(x) =~= hd(x));
        }
    }
}

} // verus!
