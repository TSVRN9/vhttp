//! What `H3ServerG`'s queue lets go of, in lemmas over views (split from `reset_with` and `flush_front`, h3s_pump.rs, for their
//! rlimit on every seed): an entry dropped for a reset, the front entry popped, the front entry turned to the back.
#![cfg(verus_keep_ghost)]
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::conn_vocab::*;
use crate::api_spec::h3s_view::SpecPending;
use crate::conn::conn_peer_inv;
use crate::h3_server_api::*;
use crate::h3s_ans::*;
use crate::h3s_g1::*;
use crate::h3s_glue::*;
use crate::h3s_held::*;
use crate::h3s_pend::*;
use crate::h3s_pump::*;
use crate::h3s_queue::*;
use crate::h3s_relall::*;
use crate::h3s_resets::*;
use crate::h3s_rr::*;
use crate::h3s_tx::*;
use crate::h3s_why::*;
use crate::recv_stream::SpecStreamEvent;
use crate::streams::Streams;
use h3::api_spec::h3_view::*;
use h3::conn::SpecOutput;
use h3::api_spec::h3_vocab::*;

verus! {

/// `PendQ::remove_id` of the stream the step is about keeps the queue's invariants.
#[verifier::spinoff_prover]
pub proof fn lemma_queue_cut(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    v0: Seq<SpecPending>,
    v1: Seq<SpecPending>,
    id: u64,
    g: nat,
    rest: Seq<SpecStreamEvent>,
    tail: Seq<SpecStreamEvent>,
    nw: SpecOutput,
)
    requires
        pq_ids_distinct(v0),
        pq_ids_distinct(v1),
        pq_has(v0, id) ==> exists|k: int| 0 <= k < v0.len() && v0[k].id == id && pq_swapped(v0, v1, k),
        !pq_has(v0, id) ==> v1 == v0,
        h3s_qsize(v0, g),
        h3s_pend_ok(c, h, es, v0),
        h3s_batch_pend(h, v0, tail),
        h3s_write_ok(c, h, es, v0, tail, nw),
        h3s_rel_all(c, h, es, v0, rest, Some(id)),
    ensures
        pq_kept_order(v0, v1),
        h3s_qsize(v1, g),
        h3s_pend_ok(c, h, es, v1),
        h3s_batch_pend(h, v1, tail),
        h3s_write_ok(c, h, es, v1, tail, nw),
        h3s_rel_all(c, h, es, v1, rest, Some(id)),
{
    lemma_order_refl(v0);
    if pq_has(v0, id) {
        let k = choose|k: int| 0 <= k < v0.len() && v0[k].id == id && pq_swapped(v0, v1, k);
        lemma_within_swapped(v0, v1, k);
        lemma_order_swapped(v0, v1, k);
        lemma_ra_swapped(c, h, es, v0, v1, k, rest, Some(id));
    } else {
        lemma_within_refl(v0);
    }
    lemma_qsize_within(v0, v1, g);
    lemma_pend_within(c, h, es, v0, v1, tail);
    lemma_write_within(c, h, es, v0, v1, tail, nw);
}

/// The reset itself, once the stream's entry is out of the queue: what the glue keeps over it.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_kept(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    v0: Seq<SpecPending>,
    v1: Seq<SpecPending>,
    em: Emitted,
    rest: Seq<SpecStreamEvent>,
    tail: Seq<SpecStreamEvent>,
    nw: SpecOutput,
    id: u64,
    code: u64,
    c: u64,
)
    requires
        conn_peer_inv(c0),
        conn_peer_inv(c1),
        conn_step_stream_reset(c0, c1, id, c),
        c <= wire::varint::VARINT_MAX,
        allowed_h3s_wire_err(code, c),
        id != 3,
        out_why(c0, h.v_goaways(), SpecOutput::ResetStream { stream_id: id, code }),
        resets_ok(c0),
        h3s_why(c0, h.v_goaways()),
        h3s_es_inv(c0, h, es),
        h3s_fin_ok(c0, h, es),
        h3s_tx_all(c0, h, es, v0, em, rest, Some(id)),
        h3s_pend_ok(c0, h, es, v0),
        !pq_has(v1, id),
        pq_has(v0, id) ==> exists|k: int| 0 <= k < v0.len() && v0[k].id == id && pq_swapped(v0, v1, k),
        !pq_has(v0, id) ==> v1 == v0,
        h3s_pend_ok(c0, h, es, v1),
        h3s_batch_ok(es, rest),
        h3s_write_ok(c0, h, es, v1, tail, nw),
        h3s_rel_all(c0, h, es, v1, rest, Some(id)),
    ensures
        ({
            let e1 = h3s_es_next(c0, c1, es);
            &&& h3s_rel_all(c1, h, e1, v1, rest, Some(id))
            &&& h3s_tx_all(c1, h, e1, v1, em, rest, Some(id))
            &&& resets_ok(c1)
            &&& h3s_why(c1, h.v_goaways())
            &&& h3s_es_inv(c1, h, e1)
            &&& h3s_pend_ok(c1, h, e1, v1)
            &&& h3s_fin_ok(c1, h, e1)
            &&& ctrl_ready(es) ==> ctrl_ready(e1)
            &&& ans_kept(c0, es, c1, e1)
            &&& h3s_batch_ok(e1, rest)
            &&& h3s_write_ok(c1, h, e1, v1, tail, nw)
            &&& forall|y: u64| tx_ready(c0, es, y) ==> #[trigger] tx_ready(c1, e1, y)
        }),
        rest.len() > 0 ==> outs_kept(c0, c1),
        crate::h3s_quits::had(es, id) ==> crate::h3s_quits::quit_at(c1, id),
        pump_kept(c1, c0),
        c1.lc == c0.lc,
        c1.v_events_spec() == c0.v_events_spec(),
{
    lemma_rx_step_of_by(c0, c1, None, Some(id));
    lemma_why_reset(c0, c1, h.v_goaways(), id, c);
    if crate::h3s_quits::had(es, id) {
        crate::h3s_quits::lemma_quit_reset(c0, c1, h, es, id, c);
    }
    lemma_link_ended(c0, h, es, rest);
    lemma_g_step(c0, c1, h, es, v1);
    lemma_write_step(c0, c1, h, es, v1, tail, nw);
    lemma_pump_kept_reset(c0, c1, id, c);
    lemma_tx_dropped(v0, v1, id);
    lemma_tx_reset(c0, c1, h, es, v0, v1, em, rest, Some(id), id, c);
    lemma_tx_ready_step(c0, c1, h, es);
    lemma_batch_step(c0, c1, h, es, rest);
}

/// The front entry, written whole or refused, leaves the queue: a request stream's release is then the one owed.
#[verifier::spinoff_prover]
pub proof fn lemma_front_popped(c: SpecConn, h: SpecH3, es: Option<Streams>, v: Seq<SpecPending>, held: Map<u64, h3::message::SpecRequest>, g: nat)
    requires
        v.len() > 0,
        pq_ids_distinct(v),
        pq_ids_distinct(v.skip(1)),
        h3s_qsize(v, g),
        h3s_pend_ok(c, h, es, v),
        h3s_rel_all(c, h, es, v, Seq::empty(), None),
        h3s_held_at(h, held, None),
        h3s_entry_ok(c, h, es, v[0].id, v[0].data.len()),
    ensures
        h3s_qsize(v.skip(1), g),
        h3s_pend_ok(c, h, es, v.skip(1)),
        !pq_has(v.skip(1), v[0].id),
        ({
            let ex = if v[0].id % 4 == 0 { Some(v[0].id) } else { None };
            &&& h3s_rel_all(c, h, es, v.skip(1), Seq::empty(), ex)
            &&& h3s_held_at(h, held, ex)
        }),
{
    let id = v[0].id;
    lemma_within_skip1(v);
    lemma_pend_within(c, h, es, v, v.skip(1), Seq::empty());
    lemma_qsize_within(v, v.skip(1), g);
    assert forall|j: int| 0 <= j < v.skip(1).len() implies (#[trigger] v.skip(1)[j]).id != id by {
        assert(v.skip(1)[j] == v[j + 1]);
        assert(!pq_same(v, 0, j + 1));
    }
    if id % 4 == 0 {
        lemma_ra_ex(c, h, es, v, Seq::empty(), id);
        lemma_held_ex(h, held, id);
        lemma_ra_pop(c, h, es, v, Seq::empty(), Some(id));
    } else {
        lemma_ra_pop(c, h, es, v, Seq::empty(), None);
    }
}

/// The front entry, written in part, goes behind the others.
#[verifier::spinoff_prover]
pub proof fn lemma_front_turned(c: SpecConn, h: SpecH3, es: Option<Streams>, v: Seq<SpecPending>, off: nat, g: nat)
    requires
        v.len() > 0,
        pq_ids_distinct(pq_rotated(v, off)),
        h3s_qsize(v, g),
        h3s_pend_ok(c, h, es, v),
        h3s_rel_all(c, h, es, v, Seq::empty(), None),
    ensures
        h3s_qsize(pq_rotated(v, off), g),
        h3s_pend_ok(c, h, es, pq_rotated(v, off)),
        h3s_rel_all(c, h, es, pq_rotated(v, off), Seq::empty(), None),
        pq_rotated(v, off).len() != v.skip(1).len(),
{
    lemma_within_rotated(v, off);
    lemma_pend_within(c, h, es, v, pq_rotated(v, off), Seq::empty());
    lemma_qsize_within(v, pq_rotated(v, off), g);
    lemma_ra_rotated(c, h, es, v, off, Seq::empty(), None);
}

} // verus!
