//! What h3 keeps of a request's method (`ReqState::is_head`) is what the stream's bytes say: a request it takes for a HEAD is one. So
//! where the application's response is judged against the method (`valid_response_f`, RFC 9110 §9.3.2), it is the method the client sent.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::h3_codes::*;
use super::h3_heads::*;
use super::h3_step::*;
use super::h3_view::*;
use super::h3_vocab::*;
use crate::api::*;
use crate::conn::*;
use crate::message::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::req_head::{lemma_request_head_stays, rfc_request_head};

verus! {

/// Request stream `x`: if it counts as a HEAD, the request its bytes carry is one.
pub open spec fn verb_one(v: SpecH3, x: u64) -> bool {
    v.v_req_state(x)->0.is_head ==> (rfc_request_head(v.v_req_hist(x).0) matches Some(q) && q.method == lit_head_method())
}

/// While h3 is open: `verb_one` of every stream it tracks.
#[verifier::opaque]
pub open spec fn h3_verb_ok(v: SpecH3) -> bool {
    !v.v_closed() ==> forall|x: u64| #[trigger] v.v_req_known(x) ==> verb_one(v, x)
}

/// A call that hears nothing: what is tracked was, with the method and the bytes it had.
pub proof fn lemma_verb_kept(v0: SpecH3, v1: SpecH3)
    requires
        h3_verb_ok(v0),
        v0.v_closed() ==> v1.v_closed(),
        forall|x: u64| #[trigger]
            v1.v_req_known(x) && !v1.v_closed() ==> v0.v_req_known(x) && v1.v_req_state(x)->0.is_head == v0.v_req_state(x)->0.is_head
                && v1.v_req_hist(x) == v0.v_req_hist(x),
    ensures
        h3_verb_ok(v1),
{
    reveal(h3_verb_ok);
}

pub proof fn lemma_verb_fresh(v: SpecH3)
    requires
        forall|x: u64| !v.v_req_known(x),
    ensures
        h3_verb_ok(v),
{
    reveal(h3_verb_ok);
}

/// Stream `id` after its bytes grew by `data`.
#[verifier::spinoff_prover]
proof fn lemma_verb_fed(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        !old.v_closed(),
        !new.v_closed(),
        old.v_req_known(id) ==> verb_one(old, id),
        v_req_fed(old, new, id, data, fin, o),
        new.v_req_known(id),
    ensures
        verb_one(new, id),
{
    hide(crate::request::rfc_request_stream);
    hide(req_outs);
    let s0 = v_state_before(old, id);
    if s0.is_head {
        assert(old.v_req_receiving(id));
        lemma_request_head_stays(old.v_req_hist(id).0, data);
    } else if head_req(o) {
        let j = choose|j: int| 0 <= j < o.len() && is_head_request(#[trigger] o[j]);
        assert(o[j] is Request);
        lemma_heads_fed(old, new, id, data, fin, o);
    }
}

/// `on_stream_data` keeps it.
pub proof fn lemma_verb_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_verb_ok(old),
        h3_inv(old),
        h3_inv(new),
    ensures
        h3_verb_ok(new),
{
    hide(v_req_fed);
    super::h3_codes::lemma_added_empty(o1);
    let o = outs_view(o1);
    assert(!old.v_closed() ==> (id % 4 != 0 ==> !old.v_req_known(id)));
    if !new.v_closed() {
        assert(!old.v_closed());
        assert forall|x: u64| #[trigger] new.v_req_known(x) implies verb_one(new, x) by {
            reveal(h3_verb_ok);
            assert(new.v_req_known(x) ==> x % 4 == 0);
            if x != id {
                assert(new.v_req_state(x) == old.v_req_state(x));
                assert(new.v_req_hist(x) == old.v_req_hist(x));
                assert(old.v_req_known(x));
            } else {
                assert(v_req_call(old, new, id, data, fin, o));
                if old.v_req_receiving(id) || (!old.v_req_known(id) && !v_rejected_id(old, id)) {
                    lemma_verb_fed(old, new, id, data, fin, o);
                }
            }
        }
    }
    reveal(h3_verb_ok);
}

} // verus!
