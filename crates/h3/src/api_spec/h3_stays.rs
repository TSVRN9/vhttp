//! Why a request stream may be reset (`rfc_h3_abort`) stays so as more of the stream is read: an error of the bytes read
//! so far, or a head among them that h3 answers itself, is still there whatever follows. Proof only.
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::h3_refused::rfc_h3_abort;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::request::*;

verus! {

proof fn lemma_body_internal(acc: Seq<SpecReqEvent>, x: Seq<u8>)
    ensures
        no_internal(add_body(acc, x)) == no_internal(acc),
{
    let b = add_body(acc, x);
    let n = if acc.len() > 0 && acc.last() is BodyBytes { acc.len() - 1 } else { acc.len() as int };
    if x.len() > 0 {
        assert forall|i: int| 0 <= i < n implies b[i] == acc[i] by {}
        assert(b[n] is BodyBytes);
        if !no_internal(acc) {
            let i = choose|i: int| 0 <= i < acc.len() && internal_head(#[trigger] acc[i]);
            assert(internal_head(b[i]));
        }
        if !no_internal(b) {
            let i = choose|i: int| 0 <= i < b.len() && internal_head(#[trigger] b[i]);
            assert(internal_head(acc[i]));
        }
    }
}

/// A head h3 answers itself, once among the events, stays among them.
proof fn lemma_internal_kept(b: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, fin: bool)
    requires
        !no_internal(acc),
    ensures
        !no_internal(rfc_req(b, ph, acc, fin).0),
    decreases b.len(),
{
    hide(rfc_headers);
    hide(rfc_req_header_error);
    hide(internal_head);
    lemma_frame_header_bounds(b);
    let j = choose|i: int| 0 <= i < acc.len() && internal_head(#[trigger] acc[i]);
    assert(internal_head(acc.push(SpecReqEvent::End)[j]));
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        let p = b.skip(h as int);
        if rfc_req_header_error(ph, ty, len) is None {
            if ty == FRAME_DATA {
                if data_over(ph, min_len(len, p)) {
                    lemma_body_internal(acc, p.take(cl_of(ph)->0 as int));
                } else if p.len() < len {
                    lemma_body_internal(acc, p);
                } else {
                    lemma_body_internal(acc, p.take(len as int));
                    lemma_internal_kept(p.skip(len as int), sub_cl(ph, len), add_body(acc, p.take(len as int)), fin);
                }
            } else if p.len() >= len {
                if ty == FRAME_HEADERS {
                    if let Ok((ev, ph2)) = rfc_headers(ph, p.take(len as int)) {
                        assert(internal_head(acc.push(ev)[j]));
                        lemma_internal_kept(p.skip(len as int), ph2, acc.push(ev), fin);
                    }
                } else {
                    lemma_internal_kept(p.skip(len as int), ph, acc, fin);
                }
            }
        }
    }
}

/// More bytes, or the end of the stream, leave the error of the bytes before them, and a head h3 answers itself.
pub proof fn lemma_req_stays(b: Seq<u8>, d: Seq<u8>, ph: Phase, acc: Seq<SpecReqEvent>, fin: bool)
    ensures
        rfc_req(b, ph, acc, false).1 is Some ==> rfc_req(b + d, ph, acc, fin) == rfc_req(b, ph, acc, false),
        !no_internal(rfc_req(b, ph, acc, false).0) ==> !no_internal(rfc_req(b + d, ph, acc, fin).0),
    decreases b.len(),
{
    hide(rfc_headers);
    hide(rfc_req_header_error);
    hide(no_internal);
    lemma_frame_header_bounds(b);
    if !no_internal(acc) {
        lemma_internal_kept(b + d, ph, acc, fin);
    }
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        lemma_frame_header_prefix(b, d);
        let p = b.skip(h as int);
        let q = (b + d).skip(h as int);
        assert(q =~= p + d);
        if rfc_req_header_error(ph, ty, len) is None {
            if ty == FRAME_DATA && data_over(ph, min_len(len, p)) {
                assert(q.take(cl_of(ph)->0 as int) =~= p.take(cl_of(ph)->0 as int));
            } else if p.len() >= len {
                let (p2, n) = (p.skip(len as int), len as int);
                assert(q.take(n) =~= p.take(n));
                assert(q.skip(n) =~= p2 + d);
                if ty == FRAME_DATA {
                    lemma_req_stays(p2, d, sub_cl(ph, len), add_body(acc, p.take(n)), fin);
                } else if ty == FRAME_HEADERS {
                    if let Ok((ev, ph2)) = rfc_headers(ph, p.take(n)) {
                        lemma_req_stays(p2, d, ph2, acc.push(ev), fin);
                    }
                } else {
                    lemma_req_stays(p2, d, ph, acc, fin);
                }
            } else if ty == FRAME_DATA {
                lemma_body_internal(acc, p);
            }
        }
    }
}

/// `rfc_h3_abort` of request stream `id` stays: more of the stream read, a stream read to its end read no further, and
/// GOAWAY IDs that never increase (RFC 9114 §5.2).
pub proof fn lemma_abort_stays(t0: super::h3_refused::RfcH3Trace, t1: super::h3_refused::RfcH3Trace, id: u64, f0: bool, f1: bool, c: u64)
    requires
        rfc_h3_abort(t0, id, f0, c),
        t0.req[id].is_prefix_of(t1.req[id]),
        f0 ==> f1 && t1.req[id] == t0.req[id],
        t0.goaways.len() > 0 ==> t1.goaways.len() > 0 && t1.goaways.last() <= t0.goaways.last(),
    ensures
        rfc_h3_abort(t1, id, f1, c),
{
    hide(rfc_req);
    hide(no_internal);
    let (a, b) = (t0.req[id], t1.req[id]);
    if !f0 {
        let d = b.skip(a.len() as int);
        assert(b =~= a + d);
        lemma_req_stays(a, d, Phase::AwaitHeaders, Seq::empty(), f1);
    }
}

} // verus!
