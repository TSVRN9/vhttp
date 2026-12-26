//! A request stream in error, as its bytes go on: once they hold an error, or the head of a request h3 answers itself, no more bytes and
//! no end make a connection error of them that was not one. So h3, which lets go of a stream there, passes over none that must end the
//! connection (RFC 9114 §4.1). Spec and proof only.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use super::h3_must::lemma_push_all_quiet;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::request::*;

verus! {

/// The bytes `b` of a request stream (`fin`: all of it) hold a connection error, and no head of a request h3 answers itself.
#[verifier::opaque]
pub open spec fn req_bad(b: Seq<u8>, fin: bool) -> bool {
    let s = rfc_request_stream(b, fin);
    s.1 is Some && s.1->0 is Connection && no_internal(s.0)
}

/// The bytes `b` settle what the stream is: a stream error, or the head of a request h3 answers itself.
#[verifier::opaque]
pub open spec fn req_settled(b: Seq<u8>) -> bool {
    let s = rfc_request_stream(b, false);
    !req_bad(b, false) && (s.1 is Some || !no_internal(s.0))
}

proof fn lemma_internal_push(a: Seq<SpecReqEvent>, e: SpecReqEvent)
    requires
        !no_internal(a),
    ensures
        !no_internal(a.push(e)),
{
    let i = choose|i: int| 0 <= i < a.len() && internal_head(#[trigger] a[i]);
    assert(a.push(e)[i] == a[i]);
}

/// Content is no head.
proof fn lemma_internal_body(a: Seq<SpecReqEvent>, x: Seq<u8>)
    ensures
        !no_internal(add_body(a, x)) == !no_internal(a),
{
    let b = add_body(a, x);
    if !no_internal(a) {
        let i = choose|i: int| 0 <= i < a.len() && internal_head(#[trigger] a[i]);
        assert(b[i] == a[i]);
    }
    if !no_internal(b) {
        let i = choose|i: int| 0 <= i < b.len() && internal_head(#[trigger] b[i]);
        assert(b[i] == a[i]);
    }
}

/// A head that came stays among the events.
proof fn lemma_internal_stays(b: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, fin: bool)
    requires
        !no_internal(acc),
    ensures
        !no_internal(rfc_req(b, ph, acc, fin).0),
    decreases b.len(),
{
    hide(rfc_headers);
    lemma_frame_header_bounds(b);
    match rfc_frame_header(b) {
        None => {
            lemma_internal_push(acc, SpecReqEvent::End);
        },
        Some((h, ty, len)) => {
            let p = b.skip(h as int);
            if rfc_req_header_error(ph, ty, len) is Some {
            } else if ty == FRAME_DATA {
                if data_over(ph, min_len(len, p)) {
                    lemma_internal_body(acc, p.take(cl_of(ph)->0 as int));
                } else if p.len() < len {
                    lemma_internal_body(acc, p);
                } else {
                    lemma_internal_body(acc, p.take(len as int));
                    lemma_internal_stays(p.skip(len as int), sub_cl(ph, len), add_body(acc, p.take(len as int)), fin);
                }
            } else if p.len() < len {
            } else if ty == FRAME_HEADERS {
                if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                    lemma_internal_push(acc, ev);
                    lemma_internal_stays(p.skip(len as int), ph2, acc.push(ev), fin);
                }
            } else {
                lemma_internal_stays(p.skip(len as int), ph, acc, fin);
            }
        },
    }
}

/// More bytes `d`, or the end, after an error change nothing, and after such a head leave it there.
proof fn lemma_req_stays(b: Seq<u8>, d: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, fin: bool)
    ensures
        rfc_req(b, ph, acc, false).1 is Some ==> rfc_req(b + d, ph, acc, fin) == rfc_req(b, ph, acc, false),
        !no_internal(rfc_req(b, ph, acc, false).0) ==> !no_internal(rfc_req(b + d, ph, acc, fin).0),
    decreases b.len(),
{
    hide(rfc_headers);
    lemma_frame_header_bounds(b);
    if !no_internal(acc) {
        lemma_internal_stays(b + d, ph, acc, fin);
    }
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        lemma_frame_header_prefix(b, d);
        let p = b.skip(h as int);
        let q = (b + d).skip(h as int);
        assert(q =~= p + d);
        if rfc_req_header_error(ph, ty, len) is Some {
        } else if ty == FRAME_DATA {
            if data_over(ph, min_len(len, p)) {
                assert(data_over(ph, min_len(len, q)));
                assert(q.take(cl_of(ph)->0 as int) =~= p.take(cl_of(ph)->0 as int));
            } else if p.len() < len {
                lemma_internal_body(acc, p);
            } else {
                assert(q.take(len as int) =~= p.take(len as int));
                assert(q.skip(len as int) =~= p.skip(len as int) + d);
                lemma_req_stays(p.skip(len as int), d, sub_cl(ph, len), add_body(acc, p.take(len as int)), fin);
            }
        } else if p.len() >= len {
            assert(q.take(len as int) =~= p.take(len as int));
            assert(q.skip(len as int) =~= p.skip(len as int) + d);
            if ty == FRAME_HEADERS {
                if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                    lemma_req_stays(p.skip(len as int), d, ph2, acc.push(ev), fin);
                }
            } else {
                lemma_req_stays(p.skip(len as int), d, ph, acc, fin);
            }
        }
    }
}

/// What the bytes settled stays so.
pub proof fn lemma_settled_on(b: Seq<u8>, d: Seq<u8>, fin: bool)
    requires
        req_settled(b),
    ensures
        req_settled(b + d),
        !req_bad(b + d, fin),
{
    reveal(req_settled);
    reveal(req_bad);
    lemma_req_stays(b, d, Phase::AwaitHeaders, Seq::empty(), fin);
    lemma_req_stays(b, d, Phase::AwaitHeaders, Seq::empty(), false);
}

/// A connection error in the first bytes of a stream is one in all of them.
pub proof fn lemma_bad_on(b: Seq<u8>, d: Seq<u8>, fin: bool)
    ensures
        req_bad(b, false) ==> req_bad(b + d, fin),
{
    reveal(req_bad);
    lemma_req_stays(b, d, Phase::AwaitHeaders, Seq::empty(), fin);
}

/// No bytes are no connection error, even at the stream's end.
pub proof fn lemma_empty_fine(fin: bool)
    ensures
        !req_bad(Seq::empty(), fin),
{
    reveal(req_bad);
    let e = Seq::<u8>::empty();
    assert(wire::varint::rfc_varint_decode(e) is None);
    assert(rfc_frame_header(e) is None);
}

/// h3 closes the connection for a connection error, unless it answers the request itself.
proof fn lemma_bad_closes(id: u64, evs: Seq<SpecReqEvent>, tr: Seq<(Seq<u8>, Seq<u8>)>, err: Option<ReqError>, cx: Ctx, o: Seq<SpecOutput>)
    requires
        req_outs(id, evs, tr, err, cx, o),
        no_internal(evs),
        err is Some && err->0 is Connection,
    ensures
        o.len() > 0 && o.last() is CloseConnection,
    decreases evs.len(),
{
    if evs.len() > 0 {
        let e2 = evs.skip(1);
        assert(!internal_head(evs[0]));
        assert forall|i: int| 0 <= i < e2.len() implies !internal_head(#[trigger] e2[i]) by {
            assert(e2[i] == evs[i + 1]);
        }
        match evs[0] {
            SpecReqEvent::Trailers(t) => lemma_bad_closes(id, e2, t, err, cx, o),
            SpecReqEvent::End => lemma_bad_closes(id, e2, Seq::empty(), err, cx, o.skip(1)),
            _ => lemma_bad_closes(id, e2, tr, err, cx, o.skip(1)),
        }
    }
}

/// A call that fed request stream `id` and left h3 open: its bytes are no error that ends the connection, and if h3 reads the stream no
/// further, it ended or they settle it.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_fine(c0: SpecH3, c1: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        v_req_fed(c0, c1, id, data, fin, o),
        !c1.v_closed(),
        outs_ok(o, false),
    ensures
        !req_bad(c1.v_req_hist(id).0, fin),
        !c1.v_req_receiving(id) ==> fin || req_settled(c1.v_req_hist(id).0),
{
    hide(rfc_req);
    let h = c1.v_req_hist(id);
    let e0 = if c0.v_req_receiving(id) { c0.v_req_hist(id).1 } else { Seq::<SpecReqEvent>::empty() };
    let t0 = if c0.v_req_receiving(id) { c0.v_req_hist(id).2 } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() };
    let ne = h.1.skip(e0.len() as int);
    let err = req_err(h.0, fin);
    if !no_internal(ne) {
        let j = choose|j: int| 0 <= j < ne.len() && internal_head(#[trigger] ne[j]);
        assert(internal_head(h.1[j + e0.len()]));
        if no_internal(concat_bodies(h.1)) {
            lemma_push_all_quiet(h.1);
        }
    } else if err is Some && err->0 is Connection {
        let cx = Ctx { fin, peer: c0.v_peer_max_field_section(), send_open: v_state_before(c0, id).send_open };
        lemma_bad_closes(id, ne, t0, err, cx, o);
        assert(o[o.len() - 1] is CloseConnection);
    }
    reveal(req_bad);
    reveal(req_settled);
}

/// The rules say something: a DATA frame first is a connection error, settled or not by what follows.
pub proof fn lemma_req_bad_rejects(b: Seq<u8>)
    requires
        rfc_frame_header(b) matches Some(x) && x.1 == FRAME_DATA,
    ensures
        req_bad(b, false),
        !req_settled(b),
{
    reveal(req_bad);
    reveal(req_settled);
    lemma_frame_header_bounds(b);
}

} // verus!
