//! `H3ServerG`'s application calls (fill H34F5): `send_response`, `send_body` and `shutdown`, each with the trait's
//! signature and ensures (inherent while the trait impl waits for pump), plus the queue's round-robin trace
//! (`pq_call`: the H3-WTGT obligation that every change of the queue is a `pq_path`).
//! - `send_response`/`send_body` run only on an empty queue (`Busy` otherwise, `allowed_h3s_send_err`), so their one
//!   write is the queue's only entry over `h3s_small` (ruling H34F5-R3); its stream is `h3_quiet_open` or drained
//!   (`lemma_send_entry`, from `H3Api` alone: the head link `h3_head_ok` and ruling H34F-R20's `h3_kept`).
//! - `shutdown` reaches h3 at most twice (H34-R4) and appends its GOAWAY to our control stream's queued bytes when they
//!   are still there (ruling H34F5-R4: RFC 9114 §6.2.1 and §5.2, the GOAWAY never overtakes the SETTINGS preamble).
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::api_spec::h3s_view::SpecRefusal;
#[cfg(verus_keep_ghost)]
use crate::h3_server_api::refusal_ok;

use crate::api::conn::ConnApi;
use crate::api::cost::*;
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
use crate::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_ensures::*;
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::{h3s_pending_bytes, pq_ctrl};
use crate::conn::B_PUMP;
use crate::h3_server_api::SendError;
use crate::h3_server_api::*;
use crate::h3s_event::*;
use crate::h3s_ans::*;
use crate::h3s_g1::*;
use crate::h3s_glue::*;
use crate::h3s_pend::*;
use crate::h3s_pump::*;
use crate::h3s_held::*;
use crate::h3s_queue::*;
use crate::h3s_rr::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_relall::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_streams_known_spec};
use crate::streams::Streams;
use crate::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use crate::h3s_drain::lemma_dropped_wf;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use h3::api::H3Api;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_inv, h3_kept, h3_quiet, x_h3_call, x_h3_send_body, x_h3_send_response, cost_log2, allowed_h3_response_err, allowed_h3_body_err};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_glue::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_height::lemma_cost_log2_mono;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_own::{lemma_wire_says, lemma_writes_other};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_wtgt::{h3_quiet_open, lemma_ctrl_quiet_kept};
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::conn::{added, goaway_id, outs_view, writes_on, resp_fields, fields_size, one_response_f, body_piece_outs, body_frames};
use h3::conn::{Output, SpecOutput};
use h3::message::Response;
use h3::codes::H3_REQUEST_CANCELLED;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
use h3::qpack::field_section::{field_line_size, fields_view, lemma_ls_nonneg, lemma_ls_snoc, lemma_ls_take, lines_size};
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_spoken::*;

verus! {

// =============================================================================
// The queue's trace over one call
// =============================================================================

/// A change of one entry's data, keeping its stream, keeps the order.
proof fn lemma_order_set(v: Seq<SpecPending>, i: int, e: SpecPending)
    requires
        0 <= i < v.len(),
        pq_ids_distinct(v),
        e.id == v[i].id,
    ensures
        pq_kept_order(v, v.update(i, e)),
{
    let w = v.update(i, e);
    assert forall|k: int, j: int, id: u64| #[trigger] pq_at(v, k, id) && #[trigger] pq_at(w, j, id) implies j <= k by {
        assert(w[j].id == v[j].id);
        assert(pq_same(v, j, k));
    }
}

// =============================================================================
// h3's step and the glue's invariant
// =============================================================================

/// A send on request stream `id` keeps G1, the FIN link, the head link and stream 3's quiet: h3 tracks no stream it
/// did not, and every FIN it has seen it had seen.
proof fn lemma_send_wf(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, id: u64)
    requires
        h3s_es_inv(c, h0, es),
        h3s_fin_ok(c, h0, es),
        h3_head_ok(h0),
        h3_send_step(h0, h1, id),
        h3_inv(h1),
        id % 4 == 0,
    ensures
        h3s_es_inv(c, h1, es),
        h3s_fin_ok(c, h1, es),
        h3_head_ok(h1),
        h3_quiet(h0, 3) ==> h3_quiet(h1, 3),
{
    lemma_hh_send(h0, h1, id);
    assert forall|y: u64| #[trigger] h3s_tracks(h1, y) implies h3s_tracks(h0, y) by {
        if y != id {
            assert(h1.v_req_state(y) == h0.v_req_state(y));
            assert(h1.v_uni_known(y) == h0.v_uni_known(y));
        } else {
            assert(h1.v_uni_known(y) ==> y % 4 == 2);
        }
    }
    if !h1.v_closed() {
        match es {
            Some(s) => {
                assert forall|x: u64| #[trigger] h3s_tracks(h1, x) implies !s.is_released(x) && x / 4 < s.peer_limit(
                    x % 4 == 0,
                ) by {
                    assert(h3s_tracks(h0, x));
                }
            },
            None => {
                assert forall|x: u64| !#[trigger] h3s_tracks(h1, x) by {
                    if h3s_tracks(h1, x) {
                        assert(h3s_tracks(h0, x));
                    }
                }
            },
        }
        assert forall|x: u64| #[trigger] h1.v_req_known(x) && h1.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c, es, x) by {
            if x != id {
                assert(h1.v_req_state(x) == h0.v_req_state(x));
            }
            assert(h0.v_req_known(x));
        }
    }
}

/// Ruling H34F-R20 (H3Api only, H34F-R12 practice): after a send on request stream `id` whose head was delivered (or
/// whose response began), the stream's entry holds (`h3s_req_entry`): h3 tracks it with no FIN seen and will not
/// write it (`h3_quiet_open`, from the head link), or it saw the FIN, so the stream is drained (`h3s_fin_ok`); h3
/// forgets it only then (`h3_kept`).
pub proof fn lemma_send_entry(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, id: u64)
    requires
        h3s_es_inv(c, h0, es),
        h3s_fin_ok(c, h0, es),
        h3_head_ok(h0),
        h3_send_step(h0, h1, id),
        h3_kept(h0, h1, id, false),
        !h0.v_closed(),
        id % 4 == 0,
        h0.v_req_known(id),
        h0.v_req_state(id)->0.head || h0.v_req_state(id)->0.resp_open,
    ensures
        h3s_req_entry(c, h1, es, id),
{
    assert(h3s_tracks(h0, id));
    assert(h3s_g1_core(h0, es));
    if h0.v_req_state(id)->0.fin_seen {
        assert(h3s_drained(c, es, id));
    } else if h1.v_req_known(id) {
        lemma_send_quiet(h0, h1, id);
    } else {
        assert(h0.v_req_known(id) && !h1.v_req_known(id) && !h1.v_closed());
    }
}

/// `shutdown`: every stream's state kept, so G1, the queue's link, the FIN and head links and stream 3's quiet hold;
/// its outputs are at most one write, a GOAWAY frame on stream 3.
proof fn lemma_shut_wf(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, o1: Seq<Output>)
    requires
        h3s_es_inv(c, h0, es),
        h3s_pend_ok(c, h0, es, p),
        h3s_fin_ok(c, h0, es),
        h3_head_ok(h0),
        h3_quiet(h0, 3),
        !h0.v_closed(),
        h3_step_shutdown(h0, h1, Seq::empty(), o1),
    ensures
        h3s_es_inv(c, h1, es),
        h3s_pend_ok(c, h1, es, p),
        h3s_fin_ok(c, h1, es),
        h3_head_ok(h1),
        h3_quiet(h1, 3),
        !h1.v_closed(),
        forall|y: u64| #[trigger] h3s_tracks(h1, y) == h3s_tracks(h0, y),
        o1.len() <= 1,
        o1.len() == 1 ==> o1[0] is StreamWrite && o1[0]->StreamWrite_stream_id == 3 && !o1[0]->StreamWrite_fin,
{
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    lemma_hh_frame(h0, h1);
    lemma_ctrl_quiet_kept(h0, h1, Seq::empty(), o1);
    assert(v_start_outs(h0) =~= Seq::<SpecOutput>::empty());
    assert(outs_view(o1).len() == o1.len());
    if o1.len() == 1 {
        assert(outs_view(o1)[0] == o1[0]@);
    }
    assert forall|y: u64| #[trigger] h3s_tracks(h1, y) == h3s_tracks(h0, y) by {
        assert(h1.v_req_state(y) == h0.v_req_state(y));
        assert(h1.v_uni_known(y) == h0.v_uni_known(y));
    }
    match es {
        Some(s) => {
            assert forall|x: u64| #[trigger] h3s_tracks(h1, x) implies !s.is_released(x) && x / 4 < s.peer_limit(
                x % 4 == 0,
            ) by {
                assert(h3s_tracks(h0, x));
            }
        },
        None => {
            assert forall|x: u64| !#[trigger] h3s_tracks(h1, x) by {
                assert(h3s_tracks(h1, x) == h3s_tracks(h0, x));
            }
        },
    }
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c, h1, es, #[trigger] p[i].id, p[i].data.len()) by {
        let s = p[i].id;
        assert(h3s_entry_ok(c, h0, es, s, p[i].data.len()));
        assert(h1.v_req_state(s) == h0.v_req_state(s));
        assert(h1.v_req_hist(s) == h0.v_req_hist(s));
    }
    assert forall|x: u64| #[trigger] h1.v_req_known(x) && h1.v_req_state(x)->0.fin_seen implies x % 4 == 0
        && h3s_drained(c, es, x) by {
        assert(h1.v_req_state(x) == h0.v_req_state(x));
        assert(h0.v_req_known(x));
    }
}

/// The bytes `shutdown`'s outputs leave on each stream: the first GOAWAY's frame on stream 3, nothing elsewhere.
proof fn lemma_shut_emits(h0: SpecH3, h1: SpecH3, o1: Seq<Output>)
    requires
        h3_quiet(h0, 3),
        !h0.v_closed(),
        h3_step_shutdown(h0, h1, Seq::empty(), o1),
    ensures
        h3s_h3_called(h0, h1),
        h3s_h3_told(h1),
        h1.v_highest_accepted() == h0.v_highest_accepted(),
        h1.v_goaways().len() <= h0.v_goaways().len() + 1,
        !h3s_h3_told(h0) ==> {
            let id = goaway_id(h0.v_highest_accepted(), Seq::empty());
            &&& h1.v_goaways() == seq![id as u64]
            &&& writes_on(outs_view(o1), 3) == h3s_goaway_bytes(id as u64)
            &&& forall|j: u64| j != 3 ==> #[trigger] writes_on(outs_view(o1), j) == Seq::<u8>::empty()
        },
{
    crate::api_spec::h3s_ensures::lemma_h3s_idle_frame(h0, h1);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    assert(v_start_outs(h0) =~= Seq::<SpecOutput>::empty());
    if !h3s_h3_told(h0) {
        assert(h0.v_goaways() =~= Seq::<u64>::empty());
        let id = goaway_id(h0.v_highest_accepted(), Seq::empty());
        let w = SpecOutput::StreamWrite { stream_id: 3, data: h3s_goaway_bytes(id as u64), fin: false };
        assert(outs_view(o1) =~= seq![w]);
        assert(h1.v_goaways() =~= seq![id as u64]);
        assert forall|j: u64| #[trigger] writes_on(outs_view(o1), j) == (if j == 3 {
            h3s_goaway_bytes(id as u64)
        } else {
            Seq::<u8>::empty()
        }) by {
            assert(seq![w].drop_last() =~= Seq::<SpecOutput>::empty());
            reveal_with_fuel(writes_on, 2);
            assert(writes_on(seq![w], j) =~= if j == 3 { h3s_goaway_bytes(id as u64) } else { Seq::<u8>::empty() });
        }
    }
}

/// `h3s_step_shutdown`'s h3 part, once h3's `shutdown` ran.
#[verifier::opaque]
pub open spec fn h3s_shut_h3(old: SpecH3Server, new: SpecH3Server) -> bool {
    &&& new.h3.v_closed() == old.h3.v_closed()
    &&& new.h3.v_highest_accepted() == old.h3.v_highest_accepted()
    &&& h3s_h3_called(old.h3, new.h3)
    &&& h3s_h3_told(new.h3)
    &&& !h3s_h3_told(old.h3) ==> {
        let id = goaway_id(old.h3.v_highest_accepted(), Seq::empty());
        &&& new.h3.v_goaways() == seq![id as u64]
        &&& new.v_emitted(3) == old.v_emitted(3) + h3s_goaway_bytes(id as u64)
    }
    &&& old.v_emitted(3).is_prefix_of(new.v_emitted(3))
    &&& forall|j: u64| j != 3 ==> #[trigger] new.v_emitted(j) == old.v_emitted(j)
    &&& h3s_own_kept(old, new)
}

/// `h3s_shut_h3` from h3's step and the write history it leaves.
proof fn lemma_shut_h3(v0: SpecH3Server, v1: SpecH3Server, o1: Seq<Output>)
    requires
        h3_quiet(v0.h3, 3),
        !v0.h3.v_closed(),
        h3_step_shutdown(v0.h3, v1.h3, Seq::empty(), o1),
        forall|j: u64| #[trigger] v1.v_emitted(j) == v0.v_emitted(j) + writes_on(outs_view(o1), j),
        o1.len() <= 1,
        o1.len() == 1 ==> o1[0] is StreamWrite && o1[0]->StreamWrite_stream_id == 3,
    ensures
        h3s_shut_h3(v0, v1),
{
    reveal(h3s_shut_h3);
    lemma_shut_emits(v0.h3, v1.h3, o1);
    assert forall|j: u64| j != 3 implies #[trigger] v1.v_emitted(j) == v0.v_emitted(j) by {
        let o = outs_view(o1);
        assert(o.len() == o1.len());
        if o1.len() == 1 {
            assert(o[0] == o1[0]@);
        }
        lemma_writes_other(o, 3, j);
        assert(v1.v_emitted(j) == v0.v_emitted(j) + writes_on(o, j));
        assert(v0.v_emitted(j) + Seq::<u8>::empty() =~= v0.v_emitted(j));
    }
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    assert(v1.v_emitted(3) == v0.v_emitted(3) + writes_on(outs_view(o1), 3));
    lemma_cat_prefix(v0.v_emitted(3), writes_on(outs_view(o1), 3));
    assert(h3s_own_kept(v0, v1)) by {
        reveal(h3s_own_at);
        assert forall|x: u64| h3s_own_at(v0.h3, v0.emitted) && x % 4 != 0 && x != 3 implies (#[trigger] (v1.emitted)(x)).len()
            == 0 by {
            assert(v1.v_emitted(x) == v0.v_emitted(x));
            assert((v0.emitted)(x).len() == 0);
        }
    }
}

/// The queue has no part in `h3s_shut_h3`.
proof fn lemma_shut_queue(v0: SpecH3Server, vm: SpecH3Server, v1: SpecH3Server)
    requires
        h3s_shut_h3(v0, vm),
        v1.h3 == vm.h3,
        v1.emitted == vm.emitted,
        v1.started == vm.started,
    ensures
        h3s_shut_h3(v0, v1),
{
    reveal(h3s_shut_h3);
    assert(v1.v_emitted(3) == vm.v_emitted(3));
    assert forall|j: u64| j != 3 implies #[trigger] v1.v_emitted(j) == v0.v_emitted(j) by {
        assert(vm.v_emitted(j) == v0.v_emitted(j));
    }
}

/// A queue of our control stream's alone has no entry of a request stream.
pub(crate) proof fn lemma_ctrl_none(p: Seq<SpecPending>, id: u64)
    requires
        pq_ctrl(p),
        id % 4 == 0,
    ensures
        !pq_has(p, id),
{
}

/// The application's write joins a queue that holds no request's output: the one entry over `h3s_small`.
proof fn lemma_app_push(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, o: SpecOutput, g: nat)
    requires
        pq_ctrl(p),
        pq_ids_distinct(p),
        h3s_pend_ok(c, h, es, p),
        h3s_qsize(p, g),
        g <= 2,
        es matches Some(s) ==> s.wf(),
        o is StreamWrite,
        o->StreamWrite_stream_id % 4 == 0,
        o->StreamWrite_data.len() <= H3S_PIECE_CAP,
        h3s_req_entry(c, h, es, o->StreamWrite_stream_id),
    ensures
        h3s_pend_ok(c, h, es, p.push(h3s_out_entry(o))),
        pq_ids_distinct(p.push(h3s_out_entry(o))),
        h3s_qsize(p.push(h3s_out_entry(o)), g),
        p.len() < H3S_PENDING_CAP,
        h3s_pending_bytes(p) + o->StreamWrite_data.len() <= H3S_PENDING_BYTES,
{
    let e = h3s_out_entry(o);
    let q = p.push(e);
    lemma_ctrl_none(p, e.id);
    assert forall|i: int| 0 <= i < q.len() implies h3s_entry_ok(c, h, es, #[trigger] q[i].id, q[i].data.len()) by {
        if i < p.len() {
            assert(q[i] == p[i]);
            assert(h3s_entry_ok(c, h, es, p[i].id, p[i].data.len()));
        }
    }
    assert(p.len() >= 2 ==> pq_same(p, 0, 1));
    crate::h3s_pend::lemma_pend_fits(c, h, es, p, e, g);
}

/// Raising the GOAWAY count keeps the sizes.
proof fn lemma_qsize_more(p: Seq<SpecPending>, g: nat)
    requires
        h3s_qsize(p, g),
    ensures
        h3s_qsize(p, g + 1),
{
}

/// Entry `i` replaced by one of its stream, within `h3s_small` (and the control cap on stream 3), keeps the sizes.
proof fn lemma_qsize_set(p: Seq<SpecPending>, i: int, e: SpecPending, g: nat)
    requires
        0 <= i < p.len(),
        h3s_qsize(p, g),
        e.data.len() <= h3s_small(),
        e.id == 3 ==> e.data.len() <= h3s_ctrl_cap(g),
    ensures
        h3s_qsize(p.update(i, e), g),
{
    let q = p.update(i, e);
    assert forall|a: int, b: int|
        0 <= a < q.len() && 0 <= b < q.len() && a != b && (#[trigger] q[a]).data.len() > h3s_small() implies (
        #[trigger] q[b]).data.len() <= h3s_small() by {
        assert(a != i);
        assert(q[a] == p[a]);
        if b != i {
            assert(q[b] == p[b]);
        }
    }
}

/// Entry `i` replaced by an entry of its stream that holds keeps the link and the distinct ids.
proof fn lemma_pend_set(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, i: int, e: SpecPending)
    requires
        0 <= i < p.len(),
        h3s_pend_ok(c, h, es, p),
        pq_ids_distinct(p),
        e.id == p[i].id,
        h3s_entry_ok(c, h, es, e.id, e.data.len()),
    ensures
        h3s_pend_ok(c, h, es, p.update(i, e)),
        pq_ids_distinct(p.update(i, e)),
{
    let q = p.update(i, e);
    assert forall|k: int| 0 <= k < q.len() implies h3s_entry_ok(c, h, es, #[trigger] q[k].id, q[k].data.len()) by {
        if k != i {
            assert(q[k] == p[k]);
            assert(h3s_entry_ok(c, h, es, p[k].id, p[k].data.len()));
        }
    }
    assert forall|a: int, b: int| 0 <= a < q.len() && 0 <= b < q.len() && #[trigger] pq_same(q, a, b) implies a == b by {
        assert(pq_same(p, a, b));
    }
}

// =============================================================================
// `send_response`'s size check
// =============================================================================

/// A connection that keeps its invariants, its lifecycle and its handshake had the stream table it has.
proof fn lemma_table_stood(a: SpecConn, b: SpecConn)
    requires
        crate::api::conn::conn_inv(a),
        b.lc == a.lc,
        pump_kept(b, a),
    ensures
        table_stood(a, b),
{
    lemma_pump_kept_ensures(b, a);
    lemma_unfold_v_streams_known_spec(a);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
}

/// `send_response`'s relation when h3 took the response.
proof fn lemma_rel_sent(v0: SpecH3Server, v1: SpecH3Server, id: u64, resp: SpecResponse, fin: bool)
    requires
        !(v0.conn.v_phase_spec() is Open) ==> v1.pending.len() <= v0.pending.len(),
        crate::api::conn::conn_inv(v0.conn),
        v0.v_idle_spec(),
        !h3s_resp_over(resp),
        h3s_answers(v0, id),
        pump_kept(v1.conn, v0.conn),
        h3s_h3_called(v0.h3, v1.h3),
        h3s_app_call(v0.h3, v1.h3, id),
        v1.conn.lc == v0.conn.lc,
        v1.started == v0.started,
        v1.heard == v0.heard,
        v1.refused == v0.refused,
        v1.parts == if fin { v0.parts } else { v0.parts.insert(id) },
        v1.held == v0.held.remove(id),
        !v1.h3.v_req_answerable(id),
        exists|a: Seq<SpecOutput>| #[trigger]
            one_response_f(a, id, resp, fin) && forall|j: u64| #[trigger]
                v1.v_emitted(j) == v0.v_emitted(j) + writes_on(a, j),
    ensures
        h3s_step_send_response(v0, v1, id, resp, fin, Seq::empty(), Seq::empty(), Ok(())),
{
    lemma_table_stood(v0.conn, v1.conn);
    lemma_pump_kept_ensures(v1.conn, v0.conn);
    lemma_pump_on(v1.conn, v0.conn);
    assert(v1.held.dom() =~= v0.held.dom().remove(id));
    assert(!(v0.conn.v_phase_spec() is Open) ==> h3s_queue_kept(v0, v1));
    reveal(h3s_step_send_response);
}

/// h3 refused the response to a request it still has the application answer: for one of `refusal_ok`'s reasons, since what it takes for a
/// HEAD is one (`h3_verb_ok`).
proof fn lemma_refusal(v: SpecH3Server, id: u64, resp: SpecResponse, fin: bool)
    requires
        h3s_held_at(v.h3, v.held, None),
        h3::api_spec::h3_verb::h3_verb_ok(v.h3),
        !v.h3.v_closed(),
        allowed_h3_response_err(v.h3, id, resp, fin) || h3s_resp_over(resp),
    ensures
        v.h3.v_req_answerable(id) ==> refusal_ok(v.h3.v_peer_max_field_section(), SpecRefusal { req: v.held[id], resp, fin }),
{
    reveal(h3s_held_at);
    reveal(h3::api_spec::h3_verb::h3_verb_ok);
    reveal(refusal_ok);
    if v.h3.v_req_answerable(id) {
        assert(v.h3.v_req_known(id));
        assert(v.held.contains_key(id));
    }
}

/// `send_response`'s relation when the response was refused and its request cancelled.
proof fn lemma_rel_cancelled(v0: SpecH3Server, v1: SpecH3Server, id: u64, resp: SpecResponse, fin: bool)
    requires
        !(v0.conn.v_phase_spec() is Open) ==> v1.pending.len() <= v0.pending.len(),
        crate::api::conn::conn_inv(v0.conn),
        v0.v_idle_spec(),
        pump_kept(v1.conn, v0.conn),
        h3s_h3_called(v0.h3, v1.h3),
        h3s_app_call(v0.h3, v1.h3, id),
        v1.conn.lc == v0.conn.lc,
        v1.started == v0.started,
        v1.heard == v0.heard,
        v1.parts == v0.parts,
        v1.emitted == v0.emitted,
        v1.refused == if !v0.h3.v_closed() && v0.h3.v_req_answerable(id) { v0.refused.insert(id, SpecRefusal { req: v0.held[id], resp, fin }) } else { v0.refused },
        v1.held == v0.held.remove(id),
        !v1.h3.v_req_answerable(id),
        !v0.h3.v_closed() && v0.h3.v_req_answerable(id) ==> h3s_answers(v0, id),
        !v0.h3.v_closed() && v0.h3.v_req_answerable(id) ==> h3s_cancel_conn(v0.conn, v1.conn, id),
    ensures
        h3s_step_send_response(v0, v1, id, resp, fin, Seq::empty(), Seq::empty(), Err(SendError::Rejected)),
{
    lemma_table_stood(v0.conn, v1.conn);
    lemma_pump_kept_ensures(v1.conn, v0.conn);
    lemma_pump_on(v1.conn, v0.conn);
    assert(v1.held.dom() =~= v0.held.dom().remove(id));
    assert(!(v0.conn.v_phase_spec() is Open) ==> h3s_queue_kept(v0, v1));
    reveal(h3s_step_send_response);
}

/// The most header lines `resp_over` reads: each adds at least 32 to the size, so past `H3S_PIECE_CAP / 32` the
/// response is over.
pub const SCAN_MAX: u64 = 0x8000;

/// `a` then `b`, in a buffer of their length, which the caller reports.
fn joined(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    requires
        a@.len() + b@.len() <= usize::MAX,
    ensures
        r@ == a@ + b@,
{
    let mut r: Vec<u8> = Vec::with_capacity(a.len() + b.len());
    r.extend_from_slice(a);
    r.extend_from_slice(b);
    assert(r@ =~= a@ + b@);
    r
}

/// Whether `resp` is over what the glue holds at once (`h3s_resp_over`), by a scan of its header lines that stops once
/// the size passes `H3S_PIECE_CAP`.
pub fn resp_over(resp: &Response, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(b).n() >= SCAN_MAX + 1,
    ensures
        final(b).asked() <= old(b).asked(),
        r == h3s_resp_over(resp@),
        old(b).n() - final(b).n() <= SCAN_MAX + 1,
{
    let ghost hv = resp@.headers;
    proof {
        lemma_resp_size(resp@);
        lemma_ls_nonneg(hv);
    }
    tick(Tracked(b), 1);
    let cap: usize = H3S_PIECE_CAP as usize;
    let bl = resp.body.len();
    if bl > cap {
        return true;
    }
    // The `:status` line (42), the section's two prefix bytes and the two frame headers (32).
    let mut sum: usize = 76 + bl;
    if sum > cap {
        return true;
    }
    let n = resp.headers.len();
    let mut i: usize = 0;
    proof {
        assert(hv.take(0) =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
    }
    while i < n
        invariant
            b.asked() <= old(b).asked(),
            hv == resp@.headers,
            hv == fields_view(resp.headers@),
            n == resp.headers@.len(),
            i <= n,
            cap == H3S_PIECE_CAP,
            sum <= cap,
            sum == 76 + bl + lines_size(hv.take(i as int)),
            32 * i <= sum,
            b.n() + i == old(b).n() - 1,
            old(b).n() >= SCAN_MAX + 1,
            fields_size(resp_fields(resp@)) == 42 + lines_size(hv),
            bl == resp@.body.len(),
        decreases n - i,
    {
        proof {
            assert(i < SCAN_MAX);
        }
        tick(Tracked(b), 1);
        let nl = resp.headers[i].name.len();
        let vl = resp.headers[i].value.len();
        proof {
            assert(hv[i as int] == resp.headers@[i as int]@);
            assert(hv.take(i as int + 1) =~= hv.take(i as int).push(hv[i as int]));
            lemma_ls_snoc(hv.take(i as int), hv[i as int]);
            lemma_ls_take(hv, i as int + 1);
            assert(field_line_size(hv[i as int]) == nl + vl + 32);
        }
        if nl > cap - sum {
            return true;
        }
        sum = sum + nl;
        if vl > cap - sum {
            return true;
        }
        sum = sum + vl;
        if 32 > cap - sum {
            return true;
        }
        sum = sum + 32;
        i = i + 1;
    }
    proof {
        assert(hv.take(n as int) =~= hv);
    }
    false
}

// =============================================================================
// The calls
// =============================================================================

/// The glue's own work per call besides h3's, the scan and the flush: the queue lookups, the entry's
/// bytes and the drop of h3's output list (`S_LIST`).
pub const S_STEP: u64 = 0x1000;

/// The part of `S_STEP` that is the drop of h3's output list: at most two slots (`shutdown`) visited and the buffer freed
/// (`cap() + 1`, ruling 13).
pub const S_LIST: u64 = 3;

/// What `cancel` spends at most: h3's `answerable` and `on_stop_sending`, `held_sync` (or a head's removal), the reset,
/// the stop, a release and the drop of h3's (empty) output list, which the removal's share pays: it is spent only when
/// h3 is not called.
pub open spec fn x_cancel() -> nat {
    0x5A00 + 0x5A00 + 0x8000 + c_held_op() + 2 * x_conn(0) + x_rel()
}

/// The cancel's `on_stop_sending` on request stream `id` (h3 open) is a send-like step (`h3_send_step`): it writes
/// nothing, keeps h3 open, and leaves `id` no longer answerable.
proof fn lemma_send_step_stop(h0: SpecH3, h1: SpecH3, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        !h0.v_closed(),
        id % 4 == 0,
    ensures
        h3_send_step(h0, h1, id),
        !h1.v_req_answerable(id),
        !h1.v_closed(),
        o1.len() == 0,
{
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    assert(outs_view(o1).len() == o1.len());
    assert(writes_on(Seq::<SpecOutput>::empty(), 3) =~= Seq::<u8>::empty());
    assert(h0.v_ctrl_bytes() + Seq::<u8>::empty() =~= h0.v_ctrl_bytes());
}

/// The cancelled stream `id` (answerable in `h0`, h3 open) after the cancel's `on_stop_sending`: h3 will not write it
/// again (its sending part closed, `h3_quiet_open`) or let go of it only after its FIN (drained): a request entry, so
/// `release_done` may hand it back.
proof fn lemma_cancel_entry(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, id: u64, code: u64, o1: Seq<Output>)
    requires
        h3s_es_inv(c, h0, es),
        h3s_fin_ok(c, h0, es),
        h3_head_ok(h0),
        !h0.v_closed(),
        h0.v_req_answerable(id),
        id % 4 == 0,
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
    ensures
        h3s_req_entry(c, h1, es, id),
{
    assert(h3s_tracks(h0, id));
    assert(h0.v_req_receiving(id) ==> h3::api::h3_has_head(h0.v_req_hist(id).1));
}

/// h3's response is one write on its stream, within the response's write bound.
proof fn lemma_one_resp(a: Seq<SpecOutput>, id: u64, r: SpecResponse, fin: bool)
    requires
        one_response_f(a, id, r, fin),
    ensures
        a.len() == 1,
        a[0] is StreamWrite,
        a[0]->StreamWrite_stream_id == id,
{
    reveal(one_response_f);
}

/// What a call may spend besides h3's call: the scan, the queue work, and a flush, within `pump`'s share for no events.
proof fn lemma_send_budget(n: nat)
    ensures
        x_h3s_pump(0, n) >= x_sweep() + x_flush() + SCAN_MAX + 1 + 2 * S_STEP + 0x1000 + x_h3_call(n) + 0x2000 + 0x8000
            + x_cancel(),
{
    lemma_held_values();
    lemma_conn_cost_values();
    h3::api::lemma_h3_cost_values();
    lemma_h3s_cost_values();
    assert(B_PUMP == 8192);
    assert(x_fstep() == 0x5_0070);
    assert(x_sweep() == 104 * 0x9_0070);
    assert(x_flush() == 0x4_0000 * 8208 + 16 * 0x5_0070);
    let k = x_h3s_call(n);
    assert(x_h3s_pump(0, n) == c_h3s_byte() * (0 + B_PUMP as nat + 1) + (0 + 1) * k);
    assert((0 + 1) * k == k) by (nonlinear_arith);
    assert(x_h3s_pump(0, n) >= 0x10_0000 * 8193 + x_h3s_call(n));
    assert(0x100 * (cost_log2(n) + 1) <= 0x1000 * (cost_log2(n) + 1)) by (nonlinear_arith);
}

/// h3's call on a state no larger than the glue's costs no more than the glue's bound names.
proof fn lemma_h3_le(hn: nat, n: nat)
    requires
        hn <= n,
    ensures
        x_h3_call(hn) <= x_h3_call(n),
{
    lemma_cost_log2_mono(hn, n);
    h3::api::lemma_h3_cost_values();
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// Queues h3's write of the application's response or body piece on request stream `id`, with no request's output queued.
    fn queue_app(&mut self, o: Output, open: bool, Tracked(b): Tracked<&mut Budget>)
        requires
            open == (old(self).conn.view().v_phase_spec() is Open),
            old(self).wf_at(Seq::empty(), Some(o->StreamWrite_stream_id)),
            // With the write counted, the streams' invariant holds.
            ans_ok(
                old(self).conn.view(),
                old(self).h3.view(),
                old(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, seq![o@]),
                old(self).heard@,
            ),
            crate::h3s_quits::quits_ok(
                old(self).conn.view(),
                old(self).h3.view(),
                old(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, seq![o@]),
                old(self).heard@,
                None,
            ),
            h3s_held_at(old(self).h3.view(), held_view(old(self).held), None),
            pq_ctrl(old(self).pend.view()),
            o is StreamWrite,
            o->StreamWrite_stream_id % 4 == 0,
            o->StreamWrite_data@.len() <= H3S_PIECE_CAP,
            // it ends no stream nothing was said on
            o->StreamWrite_fin ==> (old(self).emitted@.to)(o->StreamWrite_stream_id).len() + o->StreamWrite_data@.len() > 0,
            h3s_req_entry(old(self).conn.view(), old(self).h3.view(), old(self).es@, o->StreamWrite_stream_id),
            tx_write_ok(old(self).h3.view(), Some(o->StreamWrite_stream_id), o@),
            tx_ready(old(self).conn.view(), old(self).es@, o->StreamWrite_stream_id),
            h3s_shut_ok(old(self).view()),
            old(b).n() >= S_STEP - S_LIST,
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            final(self).held == old(self).held,
            // Nothing is queued once the connection has left Open: its streams are gone, so it could never be sent.
            final(self).pend.view() == if open { old(self).pend.view().push(h3s_out_entry(o@)) } else { old(self).pend.view() },
            final(self).conn == old(self).conn,
            final(self).h3 == old(self).h3,
            final(self).es == old(self).es,
            final(self).started == old(self).started,
            final(self).refused@ == old(self).refused@,
            final(self).emitted@.to == emitted_after(old(self).emitted@.to, seq![o@]),
            final(self).emitted@.parts == parts_put(old(self).emitted@.parts, o@),
            final(self).heard == old(self).heard,
            final(self).goaways == old(self).goaways,
            old(b).n() - final(b).n() <= S_STEP - S_LIST,
    {
        tick(Tracked(b), S_STEP - S_LIST);
        match o {
            Output::StreamWrite { stream_id, data, fin } => {
                let ghost v0 = self.pend.view();
                proof {
                    lemma_ctrl_none(v0, stream_id);
                    lemma_app_push(self.conn.view(), self.h3.view(), self.es@, v0, o@, self.goaways as nat);
                }
                self.pend.push_new(PEntry { id: stream_id, data, off: 0, fin });
                proof {
                    lemma_tx_push(self.conn.view(), self.h3.view(), self.es@, v0, self.emitted@, o@, Seq::empty(), Some(stream_id));
                    let v1 = self.pend.view();
                    assert(v0.push(h3s_out_entry(o@)) =~= v1);
                    crate::h3s_live::lemma_lag_ctrl(v0, v1.last());
                    lemma_ra_push(self.conn.view(), self.h3.view(), self.es@, v0, v1.last(), Seq::empty(), Some(stream_id));
                    assert(v1[v0.len() as int].id == stream_id);
                    lemma_ra_queued(self.conn.view(), self.h3.view(), self.es@, v1, Seq::empty(), stream_id);
                }
                self.emitted = Ghost(em_put(self.emitted@, o@));
                proof {
                    let e0 = old(self).emitted@.to;
                    assert forall|j: u64| #[trigger] em_out(e0, o@)(j) == emitted_after(e0, seq![o@])(j) by {
                        lemma_em_out(e0, o@, j);
                    }
                    assert(em_out(e0, o@) =~= emitted_after(e0, seq![o@]));
                }
            },
            _ => {
                proof {
                    assert(false);
                }
            },
        }
        if !open {
            let ghost g1 = *self;
            proof {
                self.conn.lemma_wf();
            }
            self.pend.pop_back();
            proof {
                assert(self.pend.view() =~= g1.pend.view().subrange(0, self.pend.view().len() as int));
                lemma_dropped_wf(g1, *self, 0);
                assert(self.pend.view() =~= old(self).pend.view());
            }
        }
    }

    /// h3's call for the response, no request's output queued: the glue's invariant kept, and an accepted response's write is a
    /// queue entry (`lemma_send_entry`).
    #[verifier::spinoff_prover]
    fn call_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        requires
            old(self).wf(),
            pq_ctrl(old(self).pend.view()),
            old(self).started,
            id % 4 == 0,
            !h3s_resp_over(resp@),
            old(b).n() >= x_h3_send_response(resp@, old(self).mem_len()) + 0x8000,
        ensures
            sized() ==> final(b).asked() <= old(b).asked() + h3::api_spec::mem_ask::m_h3_respond(h3::conn::fields_size(h3::conn::resp_fields(resp@)) as nat + resp@.body.len()),
            h3s_h3_called(old(self).h3.view(), final(self).h3.view()),
            // Ruling H3W-R18a: until its write is queued, `id`'s release is the one owed.
            final(self).wf_at(Seq::empty(), Some(id)),
            h3s_held_at(final(self).h3.view(), held_view(final(self).held), None),
            // C34: `id`'s head goes once h3 no longer lets it be answered (`held_sync`).
            final(self).h3.view().v_req_answerable(id) ==> final(self).held == old(self).held,
            !final(self).h3.view().v_req_answerable(id) ==> held_view(final(self).held) == held_view(old(self).held).remove(id),
            r.0 is Ok ==> !final(self).h3.view().v_req_answerable(id) && old(self).h3.view().v_req_answerable(id),
            r.0 is Err ==> final(self).h3.view() == old(self).h3.view(),
            r.0 is Err ==> final(self).h3.view().v_req_answerable(id) == old(self).h3.view().v_req_answerable(id)
                && final(self).h3.view().v_closed() == old(self).h3.view().v_closed(),
            h3s_app_call(old(self).h3.view(), final(self).h3.view(), id),
            !(r.0 is Ok && r.1@.len() == 1) ==> final(self).wf(),
            r.1.wf(),
            r.1.cap() == 1,
            final(self).started == old(self).started,
            final(self).refused@ == old(self).refused@,
            final(self).conn == old(self).conn,
            final(self).pend == old(self).pend,
            final(self).es == old(self).es,
            final(self).emitted == old(self).emitted,
            final(self).heard == old(self).heard,
            // With its write counted, the streams' invariant holds.
            ans_ok(
                final(self).conn.view(),
                final(self).h3.view(),
                final(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, outs_view(r.1@)),
                old(self).heard@,
            ),
            crate::h3s_quits::quits_ok(
                final(self).conn.view(),
                final(self).h3.view(),
                final(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, outs_view(r.1@)),
                old(self).heard@,
                None,
            ),
            r.0 is Err ==> allowed_h3_response_err(old(self).h3.view(), id, resp@, fin),
            r.0 is Ok ==> one_response_f(outs_view(r.1@), id, resp@, fin) && r.1@.len() == 1 && r.1@[0] is StreamWrite
                && r.1@[0]->StreamWrite_stream_id == id && r.1@[0]->StreamWrite_data@.len() <= H3S_PIECE_CAP
                && h3s_req_entry(final(self).conn.view(), final(self).h3.view(), final(self).es@, id),
            r.0 is Ok ==> tx_write_ok(final(self).h3.view(), Some(id), r.1@[0]@) && tx_ready(final(self).conn.view(), final(self).es@, id),
            old(b).n() - final(b).n() <= x_h3_send_response(resp@, old(self).mem_len()) + 0x8000,
    {
        let ghost c0 = self.conn.view();
        let ghost h0 = self.h3.view();
        let ghost hv0 = held_view(self.held);
        proof {
            lemma_asks();
            self.h3.lemma_wf();
            lemma_h3_le(self.h3.mem_len(), self.mem_len());
            lemma_ra_ex(c0, h0, self.es@, self.pend.view(), Seq::empty(), id);
        }
        let (res, outs) = self.h3.send_response(id, resp, fin, Tracked(b));
        let ghost h1 = self.h3.view();
        proof {
            self.h3.lemma_wf();
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            lemma_held_values();
        }
        self.held_sync(id, Tracked(b));
        proof {
            lemma_send_step_response(h0, h1, id, resp@, fin, outs@, res);
            lemma_tx_call(c0, h0, h1, self.es@, self.pend.view(), self.emitted@, id);
            lemma_held_send(h0, h1, hv0, held_view(self.held), id);
            lemma_held_ex(h1, held_view(self.held), id);
            lemma_ra_frame(c0, h0, h1, self.es@, self.pend.view(), Seq::empty(), id);
            lemma_rx_send(c0, h0, h1, self.es@, Seq::empty(), id);
            lemma_rx_ex(c0, h1, self.es@, Seq::empty(), id);
            if !(res is Ok && outs@.len() == 1) {
                assert(h1.v_req_state(id) == h0.v_req_state(id));
                assert(!h0.v_uni_known(id));
                lemma_ra_keep_id(c0, h0, h1, self.es@, self.pend.view(), Seq::empty(), id);
            }
            lemma_send_wf(c0, h0, h1, self.es@, id);
            h3::api_spec::h3_codes::lemma_added_empty(outs@);
            lemma_ans_response(c0, h0, h1, self.es@, self.emitted@.to, self.heard@, id, resp@, fin, outs@, res);
            crate::h3s_quits::lemma_quits_response(c0, h0, h1, self.es@, self.emitted@.to, self.heard@, id, resp@, fin, outs@, res);
            if res is Err {
                lemma_emitted_none(self.emitted@.to, outs_view(outs@));
            }
            if res is Ok {
                let a = outs_view(outs@);
                lemma_one_resp(a, id, resp@, fin);
                assert(a[0]->StreamWrite_fin == fin) by {
                    reveal(one_response_f);
                }
                assert(a[0] == outs@[0]@);
                lemma_resp_size(resp@);
                lemma_send_entry(c0, h0, h1, self.es@, id);
            }
        }
        (res, outs)
    }

    /// h3's response on request stream `id` with no request's output queued: its one write queued, then a flush.
    fn respond_h3(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            pq_ctrl(old(self).pend.view()),
            old(self).started,
            id % 4 == 0,
            !h3s_resp_over(resp@),
            old(b).n() >= x_h3_send_response(resp@, old(self).mem_len()) + 0x8000 + x_sweep() + x_flush() + S_STEP + x_conn(0),
        ensures
            !(old(self).conn.view().v_phase_spec() is Open) ==> final(self).pend.view().len() <= old(self).pend.view().len(),
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + h3::api_spec::mem_ask::m_h3_respond(h3::conn::fields_size(h3::conn::resp_fields(resp@)) as nat + resp@.body.len()) + (if r is Ok { m_h3s_flush() } else { 0 }),
            h3s_h3_called(old(self).h3.view(), final(self).h3.view()),
            final(self).wf(),
            final(self).live(),
            final(self).h3.view().v_req_answerable(id) ==> final(self).held == old(self).held,
            !final(self).h3.view().v_req_answerable(id) ==> held_view(final(self).held) == held_view(old(self).held).remove(id),
            h3s_app_call(old(self).h3.view(), final(self).h3.view(), id),
            r is Ok ==> !final(self).h3.view().v_req_answerable(id) && old(self).h3.view().v_req_answerable(id),
            r is Err ==> final(self).h3.view() == old(self).h3.view(),
            r is Err ==> final(self).h3.view().v_req_answerable(id) == old(self).h3.view().v_req_answerable(id)
                && final(self).h3.view().v_closed() == old(self).h3.view().v_closed() && final(self).conn
                == old(self).conn && final(self).pend.view() == old(self).pend.view(),
            final(self).started == old(self).started,
            final(self).refused@ == old(self).refused@,
            final(self).emitted@.parts == (if r is Ok && !fin { old(self).emitted@.parts.insert(id) } else { old(self).emitted@.parts }),
            final(self).heard@ == old(self).heard@,
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).pend.view() == old(self).pend.view() || pq_call(old(self).pend.view(), final(self).pend.view()),
            r is Err ==> allowed_h3_response_err(old(self).h3.view(), id, resp@, fin) && final(self).emitted@.to
                == old(self).emitted@.to,
            r is Ok ==> exists|a: Seq<SpecOutput>| #[trigger]
                one_response_f(a, id, resp@, fin) && forall|j: u64| #[trigger]
                    (final(self).emitted@.to)(j) == (old(self).emitted@.to)(j) + writes_on(a, j),
            old(b).n() - final(b).n() <= x_h3_send_response(resp@, old(self).mem_len()) + 0x8000 + x_sweep() + x_flush() + S_STEP + x_conn(0),
            r is Err ==> old(b).n() - final(b).n() <= x_h3_send_response(resp@, old(self).mem_len()) + 0x8000 + x_sweep() + x_flush() + S_STEP,
    {
        proof {
            lemma_pump_kept_refl(self.conn.view());
            crate::h3s_live::lemma_live_ctrl(self.conn.view(), self.pend.view());
        }
        let (res, outs) = self.call_response(id, resp, fin, Tracked(b));
        // `outs` drops at the end of this fn: its one slot visited and its buffer freed (`cap() + 1`, ruling 13).
        assert(outs.cap() + 1 == 2);
        tick(Tracked(b), 2);
        match res {
            Err(()) => Err(()),
            Ok(()) => {
                let ghost a = outs_view(outs@);
                let mut outs = outs;
                let o = outs.replace(0, Output::CloseConnection { code: 0 });
                proof {
                    assert(a =~= seq![o@]);
                    lemma_wire_says(a[0]->StreamWrite_data, resp@);
                }
                proof {
                    lemma_conn_le_glue(0, self.mem_len());
                    self.conn.lemma_wf();
                }
                let ph = self.conn.phase(Tracked(b));
                let open = matches!(ph, Phase::Open);
                self.queue_flush(o, Ghost(a), open, Tracked(b));
                Ok(())
            },
        }
    }

    /// One write of the application's on request stream `id`, no request's output queued: queued, then a flush.
    fn queue_flush(&mut self, o: Output, Ghost(a): Ghost<Seq<SpecOutput>>, open: bool, Tracked(b): Tracked<&mut Budget>)
        requires
            open == (old(self).conn.view().v_phase_spec() is Open),
            old(self).wf_at(Seq::empty(), Some(o->StreamWrite_stream_id)),
            ans_ok(
                old(self).conn.view(),
                old(self).h3.view(),
                old(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, a),
                old(self).heard@,
            ),
            crate::h3s_quits::quits_ok(
                old(self).conn.view(),
                old(self).h3.view(),
                old(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, a),
                old(self).heard@,
                None,
            ),
            h3s_held_at(old(self).h3.view(), held_view(old(self).held), None),
            pq_ctrl(old(self).pend.view()),
            a == seq![o@],
            o is StreamWrite,
            o->StreamWrite_stream_id % 4 == 0,
            o->StreamWrite_data@.len() <= H3S_PIECE_CAP,
            // it ends no stream nothing was said on
            o->StreamWrite_fin ==> (old(self).emitted@.to)(o->StreamWrite_stream_id).len() + o->StreamWrite_data@.len() > 0,
            h3s_req_entry(old(self).conn.view(), old(self).h3.view(), old(self).es@, o->StreamWrite_stream_id),
            tx_write_ok(old(self).h3.view(), Some(o->StreamWrite_stream_id), o@),
            tx_ready(old(self).conn.view(), old(self).es@, o->StreamWrite_stream_id),
            h3s_shut_ok(old(self).view()),
            old(b).n() >= x_sweep() + x_flush() + S_STEP - S_LIST,
        ensures
            !open ==> final(self).pend.view().len() <= old(self).pend.view().len(),
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_flush(),
            final(self).wf(),
            final(self).live(),
            final(self).started == old(self).started,
            final(self).refused@ == old(self).refused@,
            final(self).emitted@.parts == parts_put(old(self).emitted@.parts, o@),
            final(self).heard@ == old(self).heard@,
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            pq_call(old(self).pend.view(), final(self).pend.view()),
            forall|j: u64| #[trigger] (final(self).emitted@.to)(j) == (old(self).emitted@.to)(j) + writes_on(a, j),
            final(self).held == old(self).held,
            final(self).h3.view() == old(self).h3.view(),
            old(b).n() - final(b).n() <= x_sweep() + x_flush() + S_STEP - S_LIST,
    {
        let ghost p0 = self.pend.view();
        let ghost e0 = self.emitted@.to;
        self.queue_app(o, open, Tracked(b));
        let ghost m = self.pend.view();
        self.sweep_flush(Tracked(b));
        proof {
            assert forall|j: u64| #[trigger] (self.emitted@.to)(j) == e0(j) + writes_on(a, j) by {
                lemma_em_out(e0, o@, j);
            }
            if open {
                assert(p0.push(m.last()) =~= m);
                lemma_ctrl_none(p0, o->StreamWrite_stream_id);
                lemma_order_push(p0, m.last());
                lemma_path_one(p0, m);
                lemma_call_after(p0, m, self.pend.view(), seq![p0, m]);
            } else {
                lemma_path_refl(p0);
                let path = choose|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(p0, p0, path);
                lemma_call_after(p0, m, self.pend.view(), path);
            }
        }
    }

    /// The response head to request stream `id` and `resp.body` as the first piece of its body (refused `Busy` while
    /// earlier output waits; `Rejected` also for a response over `H3S_PIECE_CAP`), then a flush. With `fin` the
    /// response is complete; without it `send_body` continues it (ruling H34-R5).
    pub fn send_response(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= h3::api::x_h3_send_response(resp@, old(self).mem_len()) + x_h3s_pump(
                0,
                old(self).mem_len(),
            ),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_respond(h3::conn::fields_size(h3::conn::resp_fields(resp@)) as nat + resp@.body.len()),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            r.1.wf(),
            r.1.cap() == 0,
            h3s_step_send_response(old(self).view(), final(self).view(), id, resp@, fin, Seq::empty(), r.1@, r.0),
            r.0 matches Err(e) ==> allowed_h3s_send_err(old(self).view(), id, resp@, fin, e),
            // H3-WTGT: the queue changes only as one round-robin call (or not at all: `Busy`).
            final(self).pend.view() == old(self).pend.view() || pq_call(old(self).pend.view(), final(self).pend.view()),
            old(b).n() - final(b).n() <= h3::api::x_h3_send_response(resp@, old(self).mem_len()) + x_h3s_pump(
                0,
                old(self).mem_len(),
            ),
    {
        let ghost v0 = self.view();
        proof {
            lemma_send_budget(self.mem_len());
            self.h3.lemma_wf();
            lemma_pump_kept_refl(v0.conn);
            lemma_pump_kept_ensures(v0.conn, v0.conn);
            lemma_pump_on(v0.conn, v0.conn);
        }
        tick(Tracked(b), 1);
        let ev: CapVec<AppEvent> = CapVec::new(0);
        proof {
            assert(app_grew(Seq::empty(), ev@));
        }
        if !self.can_send() {
            // Busy: nothing moves (the connection too, so no flush).
            proof {
                assert(h3s_step_send_response(v0, self.view(), id, resp@, fin, Seq::empty(), ev@, Err(SendError::Busy))) by {
                    reveal(h3s_step_send_response);
                }
            }
            return (Err(SendError::Busy), ev);
        }
        // C34 (ruling COORD-R6): the application answers stream `id` (h3 takes or refuses the response): its held
        // head goes, and (ruling REJ-R1) a refused answer to a request h3 still lets be answered cancels it.
        proof {
            lemma_held_values();
        }
        if !self.started || id % 4 != 0 || self.h3_closed {
            // Ruling H34F5-R5: h3 answers nothing before `start` (fresh) nor on a stream that is not a request's, and
            // a closed h3 nothing at all: no request is owed here.
            proof {
                if !self.h3_closed {
                    assert(!v0.h3.v_req_known(id));
                }
            }
            held_remove(&mut self.held, id, Tracked(b));
            proof {
                lemma_held_drop(v0.h3, v0.held, id);
                assert(h3s_step_send_response(v0, self.view(), id, resp@, fin, Seq::empty(), ev@, Err(SendError::Rejected))) by {
                    reveal(h3s_step_send_response);
                }
            }
            return (Err(SendError::Rejected), ev);
        }
        let r = self.send_h3(id, resp, fin, Tracked(b));
        (r, ev)
    }

    /// `send_response` once h3 may be asked: the response refused for its size or by h3 cancels the request (`cancel`).
    fn send_h3(&mut self, id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: Result<(), SendError>)
        requires
            old(self).wf(),
            pq_ctrl(old(self).pend.view()),
            old(self).started,
            !old(self).h3_closed,
            id % 4 == 0,
            old(b).n() >= h3::api::x_h3_send_response(resp@, old(self).mem_len()) + x_h3s_pump(0, old(self).mem_len()) - 1
                - c_held_op(),
        ensures
            !(old(self).conn.view().v_phase_spec() is Open) ==> final(self).pend.view().len() <= old(self).pend.view().len(),
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_respond(h3::conn::fields_size(h3::conn::resp_fields(resp@)) as nat + resp@.body.len()),
            final(self).wf(),
            final(self).live(),
            h3s_step_send_response(old(self).view(), final(self).view(), id, resp@, fin, Seq::empty(), Seq::empty(), r),
            r matches Err(e) ==> allowed_h3s_send_err(old(self).view(), id, resp@, fin, e),
            final(self).pend.view() == old(self).pend.view() || pq_call(old(self).pend.view(), final(self).pend.view()),
            old(b).n() - final(b).n() <= h3::api::x_h3_send_response(resp@, old(self).mem_len()) + x_h3s_pump(
                0,
                old(self).mem_len(),
            ) - 1 - c_held_op(),
    {
        let ghost v0 = self.view();
        proof {
            lemma_send_budget(self.mem_len());
            self.h3.lemma_wf();
            lemma_held_values();
            self.conn.lemma_wf();
            self.lemma_wf();
        }
        let ghost f = SpecRefusal { req: v0.held[id], resp: resp@, fin };
        proof {
            if v0.h3.v_req_answerable(id) {
                lemma_h3s_answers(v0, id);
            }
        }
        if resp_over(resp, Tracked(b)) {
            proof {
                lemma_refusal(v0, id, resp@, fin);
            }
            self.cancel(id, Ghost(f), Tracked(b));
            proof {
                lemma_rel_cancelled(v0, self.view(), id, resp@, fin);
            }
            return Err(SendError::Rejected);
        }
        let r = self.respond_h3(id, resp, fin, Tracked(b));
        match r {
            Ok(()) => {
                proof {
                    lemma_rel_sent(v0, self.view(), id, resp@, fin);
                }
                Ok(())
            },
            Err(()) => {
                let ghost v1 = self.view();
                proof {
                    lemma_refusal(v0, id, resp@, fin);
                }
                self.cancel(id, Ghost(f), Tracked(b));
                proof {
                    assert(v1.held.remove(id) =~= v0.held.remove(id));
                    lemma_rel_cancelled(v0, self.view(), id, resp@, fin);
                }
                Err(SendError::Rejected)
            },
        }
    }

    /// ruling REJ-R1: the application's response to request stream `id` was refused. If h3 still
    /// lets `id` be answered, the request is cancelled (RFC 9114 §4.1.1): h3 closes its sending part (`on_stop_sending`),
    /// the transport resets the stream and stops its receiving part with H3_REQUEST_CANCELLED, and the stream is
    /// released if h3 let go of it. The held head goes either way.
    fn cancel(&mut self, id: u64, Ghost(f): Ghost<SpecRefusal>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            pq_ctrl(old(self).pend.view()),
            old(self).started,
            !old(self).h3_closed,
            id % 4 == 0,
            old(self).h3.view().v_req_answerable(id) ==> refusal_ok(old(self).h3.view().v_peer_max_field_section(), f),
            old(b).n() >= x_cancel(),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + h3::api_spec::mem_ask::m_h3_small() + 3 * m_c_small(),
            h3s_h3_called(old(self).h3.view(), final(self).h3.view()),
            final(self).wf(),
            final(self).live(),
            final(self).started == old(self).started,
            final(self).refused@ == if old(self).h3.view().v_req_answerable(id) { old(self).refused@.insert(id, f) } else { old(self).refused@ },
            final(self).heard@ == old(self).heard@,
            final(self).emitted == old(self).emitted,
            final(self).pend.view() == old(self).pend.view(),
            held_view(final(self).held) == held_view(old(self).held).remove(id),
            !final(self).h3.view().v_req_answerable(id),
            h3s_app_call(old(self).h3.view(), final(self).h3.view(), id),
            !final(self).h3.view().v_closed(),
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            old(self).h3.view().v_req_answerable(id) ==> h3s_cancel_conn(
                old(self).conn.view(),
                final(self).conn.view(),
                id,
            ),
            !old(self).h3.view().v_req_answerable(id) ==> final(self).conn == old(self).conn,
            old(b).n() - final(b).n() <= x_cancel(),
    {
        let ghost c0 = self.conn.view();
        let ghost h0 = self.h3.view();
        let ghost es0 = self.es@;
        let ghost hv0 = held_view(self.held);
        let ghost rf0 = self.refused@;
        let ghost rf = rf0.insert(id, f);
        let ghost gr = crate::h3s_why::grounds(h0, rf);
        proof {
            lemma_asks();
            self.h3.lemma_wf();
            h3::api::lemma_h3_cost_values();
            lemma_log2_mem(self.h3.mem_len());
            lemma_held_values();
            lemma_conn_cost_values();
            lemma_pump_kept_refl(c0);
        }
        if !self.h3.answerable(id, Tracked(b)) {
            held_remove(&mut self.held, id, Tracked(b));
            proof {
                lemma_held_drop(h0, hv0, id);
                crate::h3s_live::lemma_live_ctrl(self.conn.view(), self.pend.view());
            }
            return;
        }
        let outs = self.h3.on_stop_sending(id, H3_REQUEST_CANCELLED, Tracked(b));
        // `outs`, empty, drops at the end of this fn: its slots visited and its buffer freed (`cap() + 1`, ruling 13).
        assert(outs.cap() + 1 == 7);
        tick(Tracked(b), 7);
        let ghost h1 = self.h3.view();
        proof {
            self.h3.lemma_wf();
            lemma_log2_mem(self.h3.mem_len());
            lemma_send_step_stop(h0, h1, id, H3_REQUEST_CANCELLED, outs@);
            lemma_tx_send(c0, h0, h1, self.es@, self.pend.view(), self.emitted@, id);
            lemma_send_wf(c0, h0, h1, self.es@, id);
            lemma_cancel_entry(c0, h0, h1, self.es@, id, H3_REQUEST_CANCELLED, outs@);
            lemma_ra_ex(c0, h0, self.es@, self.pend.view(), Seq::empty(), id);
            lemma_ans_send(c0, h0, h1, self.es@, self.emitted@.to, self.emitted@.to, self.heard@, id);
            lemma_ra_frame(c0, h0, h1, self.es@, self.pend.view(), Seq::empty(), id);
            lemma_rx_send(c0, h0, h1, self.es@, Seq::empty(), id);
            lemma_rx_ex(c0, h1, self.es@, Seq::empty(), id);
        }
        self.held_sync(id, Tracked(b));
        proof {
            lemma_held_send(h0, h1, hv0, held_view(self.held), id);
            lemma_held_ex(h1, held_view(self.held), id);
        }
        proof {
            assert(h3s_why(c0, gr)) by {
                self.conn.lemma_wf();
                crate::h3s_why::lemma_why_refused_more(c0, h0, rf0, id, f);
            }
        }
        self.refused = Ghost(rf);
        self.conn.stream_reset(id, H3_REQUEST_CANCELLED, Tracked(b));
        let ghost ca = self.conn.view();
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of_by(c0, ca, None, Some(id));
            lemma_why_answerable(c0, h0, hv0, es0, id, rf);
            lemma_out_why_step(c0, ca, gr, SpecOutput::StopSending { stream_id: id, code: H3_REQUEST_CANCELLED });
            lemma_why_reset(c0, ca, gr, id, H3_REQUEST_CANCELLED);
            crate::h3s_quits::lemma_quits_cancel(c0, ca, h0, h1, self.es@, self.pend.view(), self.emitted@, self.heard@, id, H3_REQUEST_CANCELLED);
            lemma_req_entry_step(c0, ca, h1, self.es@, id);
            lemma_pump_kept_reset(c0, ca, id, H3_REQUEST_CANCELLED);
        }
        self.es = Ghost(h3s_es_next(c0, ca, self.es@));
        self.conn.stream_stop_sending(id, H3_REQUEST_CANCELLED, Tracked(b));
        let ghost cb = self.conn.view();
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of_stop(ca, cb, id);
            lemma_why_stopped(ca, cb, gr, id, H3_REQUEST_CANCELLED);
            lemma_g_step(ca, cb, h1, self.es@, self.pend.view());
            lemma_req_entry_step(ca, cb, h1, self.es@, id);
            lemma_pump_kept_stop(ca, cb, id, H3_REQUEST_CANCELLED);
            lemma_pump_kept_trans(cb, ca, c0);
        }
        self.es = Ghost(h3s_es_next(ca, cb, self.es@));
        proof {
            crate::h3s_why::lemma_why_untold(cb, h0, h1, rf);
        }
        self.release_done(id, Tracked(b));
        proof {
            lemma_pump_kept_trans(self.conn.view(), cb, c0);
            assert(h3s_cancel_mid(c0, ca, cb, self.conn.view(), id));
            lemma_cancel_pending(c0, ca, cb, self.conn.view(), id);
            crate::h3s_live::lemma_live_ctrl(self.conn.view(), self.pend.view());
        }
    }

    /// h3's call for the body piece, no request's output queued: the glue's invariant kept, and the piece's write (if any) is a
    /// queue entry.
    fn call_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        requires
            old(self).wf(),
            pq_ctrl(old(self).pend.view()),
            old(self).started,
            id % 4 == 0,
            data@.len() <= H3S_BODY_CHUNK,
            old(b).n() >= x_h3_send_body(data@.len() as nat, old(self).mem_len()),
        ensures
            sized() ==> final(b).asked() <= old(b).asked() + h3::api_spec::mem_ask::m_h3_body(data@.len() as nat),
            h3s_h3_called(old(self).h3.view(), final(self).h3.view()),
            // Ruling H3W-R18a: until its write is queued, `id`'s release is the one owed.
            final(self).wf_at(Seq::empty(), Some(id)),
            h3s_held_at(final(self).h3.view(), held_view(final(self).held), None),
            final(self).held == old(self).held,
            h3s_app_call(old(self).h3.view(), final(self).h3.view(), id),
            !(r.0 is Ok && r.1@.len() == 1) ==> final(self).wf(),
            r.1.wf(),
            r.1.cap() == 1,
            final(self).started == old(self).started,
            final(self).refused@ == old(self).refused@,
            final(self).conn == old(self).conn,
            final(self).pend == old(self).pend,
            final(self).es == old(self).es,
            final(self).emitted == old(self).emitted,
            final(self).heard == old(self).heard,
            // With its write counted, the streams' invariant holds.
            ans_ok(
                final(self).conn.view(),
                final(self).h3.view(),
                final(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, outs_view(r.1@)),
                old(self).heard@,
            ),
            crate::h3s_quits::quits_ok(
                final(self).conn.view(),
                final(self).h3.view(),
                final(self).es@,
                Seq::empty(),
                emitted_after(old(self).emitted@.to, outs_view(r.1@)),
                old(self).heard@,
                None,
            ),
            r.0 is Err ==> allowed_h3_body_err(old(self).h3.view(), id, data@),
            r.0 is Ok ==> body_piece_outs(outs_view(r.1@), id, data@, fin) && r.1@.len() <= 1,
            // the head went before it
            r.0 is Ok ==> (old(self).emitted@.to)(id).len() > 0,
            r.0 is Ok && r.1@.len() == 1 ==> r.1@[0] is StreamWrite && r.1@[0]->StreamWrite_stream_id == id
                && r.1@[0]->StreamWrite_data@.len() <= H3S_PIECE_CAP
                && h3s_req_entry(final(self).conn.view(), final(self).h3.view(), final(self).es@, id),
            r.0 is Ok && r.1@.len() == 1 ==> tx_write_ok(final(self).h3.view(), Some(id), r.1@[0]@) && tx_ready(final(self).conn.view(), final(self).es@, id),
            old(b).n() - final(b).n() <= x_h3_send_body(data@.len() as nat, old(self).mem_len()),
    {
        let ghost c0 = self.conn.view();
        let ghost h0 = self.h3.view();
        proof {
            lemma_asks();
            self.h3.lemma_wf();
            lemma_h3_le(self.h3.mem_len(), self.mem_len());
            lemma_ra_ex(c0, h0, self.es@, self.pend.view(), Seq::empty(), id);
        }
        let (res, outs) = self.h3.send_body(id, data, fin, Tracked(b));
        let ghost h1 = self.h3.view();
        proof {
            self.h3.lemma_wf();
            lemma_send_step_body(h0, h1, id, data@, fin, outs@, res);
            lemma_tx_call(c0, h0, h1, self.es@, self.pend.view(), self.emitted@, id);
            lemma_an_body(h0, h1, id, data@, fin, outs@, res);
            lemma_held_same(h0, h1, held_view(self.held));
            lemma_held_ex(h1, held_view(self.held), id);
            lemma_ra_frame(c0, h0, h1, self.es@, self.pend.view(), Seq::empty(), id);
            lemma_rx_send(c0, h0, h1, self.es@, Seq::empty(), id);
            lemma_rx_ex(c0, h1, self.es@, Seq::empty(), id);
            if !(res is Ok && outs@.len() == 1) {
                assert(h1.v_req_state(id) == h0.v_req_state(id));
                assert(!h0.v_uni_known(id));
                lemma_ra_keep_id(c0, h0, h1, self.es@, self.pend.view(), Seq::empty(), id);
            }
            lemma_send_wf(c0, h0, h1, self.es@, id);
            h3::api_spec::h3_codes::lemma_added_empty(outs@);
            lemma_ans_body(c0, h0, h1, self.es@, self.emitted@.to, self.heard@, id, data@, fin, outs@, res);
            // the response's head is written before, so `id` is not silent
            h3::api_spec::h3_codes::lemma_added_empty(outs@);
            crate::h3s_ans::lemma_emitted_only(self.emitted@.to, outs_view(outs@), id);
            if res is Err {
                lemma_emitted_none(self.emitted@.to, outs_view(outs@));
            }
            crate::h3s_quits::lemma_quits_send(
                c0, h0, h1, self.es@, self.emitted@.to, emitted_after(self.emitted@.to, outs_view(outs@)), self.heard@, id,
            );
            if outs@.len() == 0 {
                lemma_emitted_none(self.emitted@.to, outs_view(outs@));
            }
            let a = outs_view(outs@);
            assert(a.len() == outs@.len());
            if res is Ok && outs@.len() == 1 {
                assert(a[0] == outs@[0]@);
                lemma_send_entry(c0, h0, h1, self.es@, id);
                lemma_h3s_cost_values();
            }
        }
        (res, outs)
    }

    /// h3's body piece on request stream `id` with no request's output queued: its write (if any) queued, then a flush.
    fn body_h3(&mut self, id: u64, data: &[u8], fin: bool, open: bool, Tracked(b): Tracked<&mut Budget>) -> (r: Result<(), ()>)
        requires
            open == (old(self).conn.view().v_phase_spec() is Open),
            old(self).wf(),
            pq_ctrl(old(self).pend.view()),
            old(self).started,
            id % 4 == 0,
            data@.len() <= H3S_BODY_CHUNK,
            old(b).n() >= x_h3_send_body(data@.len() as nat, old(self).mem_len()) + x_sweep() + x_flush() + S_STEP,
        ensures
            !(old(self).conn.view().v_phase_spec() is Open) ==> final(self).pend.view().len() <= old(self).pend.view().len(),
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + h3::api_spec::mem_ask::m_h3_body(data@.len() as nat) + m_h3s_flush(),
            h3s_h3_called(old(self).h3.view(), final(self).h3.view()),
            final(self).wf(),
            final(self).live(),
            final(self).held == old(self).held,
            final(self).started == old(self).started,
            final(self).refused@ == old(self).refused@,
            parts_kept(old(self).emitted@.parts, final(self).emitted@.parts, id),
            r is Err ==> final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).heard@ == old(self).heard@,
            pump_kept(final(self).conn.view(), old(self).conn.view()),
            final(self).conn.view().lc == old(self).conn.view().lc,
            final(self).pend.view() == old(self).pend.view() || pq_call(old(self).pend.view(), final(self).pend.view()),
            h3s_app_call(old(self).h3.view(), final(self).h3.view(), id),
            r is Err ==> allowed_h3_body_err(old(self).h3.view(), id, data@) && final(self).emitted@.to
                == old(self).emitted@.to,
            r is Ok ==> exists|a: Seq<SpecOutput>| #[trigger]
                body_piece_outs(a, id, data@, fin) && forall|j: u64| #[trigger]
                    (final(self).emitted@.to)(j) == (old(self).emitted@.to)(j) + writes_on(a, j),
            old(b).n() - final(b).n() <= x_h3_send_body(data@.len() as nat, old(self).mem_len()) + x_sweep() + x_flush() + S_STEP,
    {
        let ghost e0 = self.emitted@.to;
        proof {
            lemma_pump_kept_refl(self.conn.view());
            crate::h3s_live::lemma_live_ctrl(self.conn.view(), self.pend.view());
        }
        let (res, outs) = self.call_body(id, data, fin, Tracked(b));
        // `outs` drops at the end of this fn: its one slot visited and its buffer freed (`cap() + 1`, ruling 13).
        assert(outs.cap() + 1 == 2);
        tick(Tracked(b), 2);
        match res {
            Err(()) => Err(()),
            Ok(()) => {
                let ghost a = outs_view(outs@);
                if outs.len() == 0 {
                    proof {
                        assert(a =~= Seq::<SpecOutput>::empty());
                        assert forall|j: u64| #[trigger] e0(j) == e0(j) + writes_on(a, j) by {
                            assert(e0(j) + Seq::<u8>::empty() =~= e0(j));
                        }
                    }
                } else {
                    let mut outs = outs;
                    let o = outs.replace(0, Output::CloseConnection { code: 0 });
                    proof {
                        assert(a =~= seq![o@]);
                    }
                    self.queue_flush(o, Ghost(a), open, Tracked(b));
                }
                Ok(())
            },
        }
    }

    /// More of request stream `id`'s response body: the first `h3s_body_taken(data.len())` bytes of `data` (refused
    /// `Busy` while earlier output waits), then a flush; returns how many were taken, FIN going with them only if they
    /// are all of `data` (ruling H34-R5).
    pub fn send_body(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<usize, SendError>,
        CapVec<AppEvent>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= h3::api::x_h3_send_body(h3s_body_taken(data@.len() as nat), old(self).mem_len())
                + x_h3s_pump(0, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_body(data@.len() as nat),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            r.1.wf(),
            r.1.cap() == 0,
            h3s_step_send_body(old(self).view(), final(self).view(), id, data@, fin, Seq::empty(), r.1@, r.0),
            r.0 matches Err(e) ==> allowed_h3s_body_err(old(self).view(), id, data@, e),
            final(self).pend.view() == old(self).pend.view() || pq_call(old(self).pend.view(), final(self).pend.view()),
            old(b).n() - final(b).n() <= h3::api::x_h3_send_body(h3s_body_taken(data@.len() as nat), old(self).mem_len())
                + x_h3s_pump(0, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            lemma_send_budget(self.mem_len());
            self.conn.lemma_wf();
            self.h3.lemma_wf();
            lemma_pump_kept_refl(v0.conn);
            lemma_pump_kept_ensures(v0.conn, v0.conn);
            lemma_pump_on(v0.conn, v0.conn);
            reveal(h3s_step_send_body);
            self.lemma_wf();
            crate::h3s_once::lemma_once_same(v0, v0);
        }
        tick(Tracked(b), 1);
        let ev: CapVec<AppEvent> = CapVec::new(0);
        proof {
            assert(app_grew(Seq::empty(), ev@));
        }
        if !self.can_send() {
            return (Err(SendError::Busy), ev);
        }
        let taken: usize = if data.len() <= H3S_BODY_CHUNK as usize { data.len() } else { H3S_BODY_CHUNK as usize };
        let piece = slice_subrange(data, 0, taken);
        let last = fin && taken == data.len();
        proof {
            assert(taken == h3s_body_taken(data@.len() as nat));
            assert(piece@ =~= data@.take(taken as int));
        }
        if !self.started || id % 4 != 0 {
            proof {
                assert(!v0.h3.v_req_known(id));
            }
            return (Err(SendError::Rejected), ev);
        }
        proof {
            lemma_conn_le_glue(0, self.mem_len());
            self.conn.lemma_wf();
        }
        // Read before h3 is asked: once the connection has left Open nothing more is queued.
        let ph = self.conn.phase(Tracked(b));
        let open = matches!(ph, Phase::Open);
        let r = self.body_h3(id, piece, last, open, Tracked(b));
        proof {
            lemma_pump_kept_ensures(self.conn.view(), v0.conn);
            lemma_table_stood(v0.conn, self.conn.view());
            lemma_pump_on(self.conn.view(), v0.conn);
            self.lemma_wf();
            // Nothing heard, and the requests held stay.
            assert(crate::h3s_once::h3s_once(v0, self.view())) by {
                reveal(h3s_held_at);
                let n = self.view();
                if n.conn.v_phase_spec() is Open {
                    assert forall|y: u64| #[trigger] n.h3.v_req_answerable(y) implies v0.h3.v_req_answerable(y) by {
                        assert(v0.held.contains_key(y));
                    }
                }
                crate::h3s_once::lemma_once_same(v0, n);
            }
        }
        match r {
            Ok(()) => {
                proof {
                    let v1 = self.view();
                    let rr: Result<usize, SendError> = Ok(taken);
                    let a = choose|a: Seq<SpecOutput>| #[trigger]
                        body_piece_outs(a, id, piece@, last) && forall|j: u64| #[trigger]
                            (self.emitted@.to)(j) == v0.v_emitted(j) + writes_on(a, j);
                    assert(h3s_body_piece(a, id, data@, fin, taken));
                    assert forall|j: u64| #[trigger] v1.v_emitted(j) == v0.v_emitted(j) + writes_on(a, j) by {
                        assert((self.emitted@.to)(j) == v0.v_emitted(j) + writes_on(a, j));
                    }
                    assert(v1.v_conn_spec().v_out_log() == v0.v_conn_spec().v_out_log());
                    assert(v1.v_started_spec() == v0.v_started_spec());
                    assert(app_grew(Seq::empty(), ev@));
                    assert(v0.v_idle_spec());
                    assert(rr->Ok_0 == h3s_body_taken(data@.len()));
                    assert(v1.v_conn_spec().v_crypto_kept(v0.v_conn_spec()));
                    assert(v_drained_kept(v1.v_conn_spec(), v0.v_conn_spec()));
                    assert(v1.refused == v0.refused);
                }
                (Ok(taken), ev)
            },
            Err(()) => {
                proof {
                    assert(self.emitted@.to == v0.emitted);
                }
                (Err(SendError::Rejected), ev)
            },
        }
    }

    /// h3's GOAWAY (at most twice, H34-R4), on our control stream: appended to its queued bytes if they are still
    /// there (ruling H34F5-R4: RFC 9114 §6.2.1, the SETTINGS frame first), else queued.
    #[verifier::spinoff_prover]
    fn goaway(&mut self, open: bool, Tracked(b): Tracked<&mut Budget>)
        requires
            open == (old(self).conn.view().v_phase_spec() is Open),
            old(self).wf(),
            old(self).started,
            old(self).goaways < 2,
            !old(self).h3_closed,
            old(b).n() >= x_h3_call(old(self).mem_len()) + S_STEP,
        ensures
            sized() ==> final(b).asked() <= old(b).asked() + h3::api_spec::mem_ask::m_h3_shutdown() + 0x1000,
            final(self).wf(),
            final(self).started == old(self).started,
            final(self).refused@ == old(self).refused@,
            final(self).emitted@.parts == old(self).emitted@.parts,
            final(self).heard@ == old(self).heard@,
            final(self).conn == old(self).conn,
            final(self).held == old(self).held,
            !open ==> final(self).pend.view().len() <= old(self).pend.view().len(),
            v_frame(old(self).h3.view(), final(self).h3.view(), None),
            final(self).h3.view().v_closed() == old(self).h3.view().v_closed(),
            forall|j: u64| j != 3 ==> #[trigger] (final(self).emitted@.to)(j) == (old(self).emitted@.to)(j),
            exists|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(old(self).pend.view(), final(self).pend.view(), path),
            h3s_shut_h3(old(self).view(), final(self).view()),
            final(self).view().held == old(self).view().held,
            final(self).view().refused == old(self).view().refused,
            old(b).n() - final(b).n() <= x_h3_call(old(self).mem_len()) + S_STEP,
    {
        let ghost v0 = self.view();
        let ghost c0 = self.conn.view();
        let ghost h0 = self.h3.view();
        let ghost m0 = self.emitted@;
        let ghost e0 = self.emitted@.to;
        let ghost p0 = self.pend.view();
        let ghost g0 = self.goaways as nat;
        let n0 = self.pend.len;
        proof {
            lemma_asks();
            self.h3.lemma_wf();
            lemma_h3_le(self.h3.mem_len(), self.mem_len());
            lemma_path_refl(p0);
        }
        let outs = self.h3.shutdown(Tracked(b));
        let ghost h1 = self.h3.view();
        proof {
            self.h3.lemma_wf();
            lemma_shut_wf(c0, h0, h1, self.es@, p0, outs@);
            lemma_shut_emits(h0, h1, outs@);
            lemma_held_frame(h0, h1, held_view(self.held));
            lemma_qsize_more(p0, g0);
            lemma_ra_h3(c0, h0, h1, self.es@, p0, Seq::empty(), None);
            lemma_rx_goaway(h0, h1);
            self.conn.lemma_wf();
            lemma_why_goaway(c0, crate::h3s_why::grounds(h0, self.refused@), crate::h3s_why::grounds(h1, self.refused@));
            lemma_rx_frame(c0, h0, h1, self.es@, Seq::empty());
            lemma_tx_ctrl(c0, h0, h1, self.es@, p0, m0);
            assert forall|j: u64| j != 3 implies e0(j) + #[trigger] writes_on(outs_view(outs@), j) == e0(j) by {
                lemma_writes_none(outs_view(outs@), 3, j);
                assert(e0(j) + Seq::<u8>::empty() =~= e0(j));
            }
        }
        tick(Tracked(b), S_STEP - S_LIST);
        // `outs` drops at the end of this fn: its two slots visited and its buffer freed (`cap() + 1`, ruling 13).
        assert(outs.cap() + 1 == 3);
        tick(Tracked(b), 3);
        self.goaways = self.goaways + 1;
        let ghost oa = outs_view(outs@);
        self.emitted = Ghost(Emitted { to: emitted_after(e0, oa), parts: self.emitted@.parts });
        proof {
            // What the queue takes below: `outs`' one write, or nothing.
            if outs@.len() == 1 {
                assert(outs_view(outs@) =~= seq![outs@[0]@]);
                assert forall|x: u64| #[trigger] (self.emitted@.to)(x) == em_add(e0, 3, outs@[0]@->StreamWrite_data)(x) by {
                    lemma_em_out(e0, outs@[0]@, x);
                }
            } else {
                assert(outs_view(outs@) =~= Seq::<SpecOutput>::empty());
                assert forall|x: u64| #[trigger] (self.emitted@.to)(x) == e0(x) by {
                    assert(e0(x) + Seq::<u8>::empty() =~= e0(x));
                }
                lemma_tx_em(c0, h1, self.es@, p0, m0, self.emitted@, Seq::empty(), None);
            }
        }
        proof {
            if oa.len() == 0 {
                assert forall|j: u64| #[trigger] (self.emitted@.to)(j) == e0(j) by {
                    assert(e0(j) + writes_on(oa, j) =~= e0(j));
                }
            }
            lemma_ans_other_ids(c0, h0, h1, self.es@, Seq::empty(), e0, self.heard@, oa, 3);
            crate::h3s_quits::lemma_quits_frame(c0, h0, h1, self.es@, Seq::empty(), e0, self.heard@, oa, 3);
            lemma_shut_h3(v0, self.view(), outs@);
        }
        let ghost vm = self.view();
        if outs.len() == 1 {
            let mut outs = outs;
            let o = outs.replace(0, Output::CloseConnection { code: 0 });
            match o {
                Output::StreamWrite { stream_id, data, fin } => {
                    proof {
                        assert(outs_view(outs@).len() == 1);
                        assert(data@.len() <= 64);
                        assert(stream_id == 3);
                    }
                    match self.pend.find(3) {
                        Some(i) => {
                            let ghost q = self.pend.view();
                            let cur = self.pend.at(i);
                            let nd = joined(cur.data.as_slice(), data.as_slice());
                            proof {
                                let e = SpecPending { data: nd@, ..q[i as int] };
                                assert(q[i as int].data.len() <= h3s_ctrl_cap(g0));
                                lemma_qsize_set(q, i as int, e, g0 + 1);
                                lemma_pend_set(c0, h1, self.es@, q, i as int, e);
                                lemma_order_set(q, i as int, e);
                                lemma_ra_set(c0, h1, self.es@, q, i as int, e, Seq::empty(), None);
                                assert(self.pend.view()[i as int].off <= self.pend.view()[i as int].data.len());
                                assert(e.data =~= q[i as int].data + data@);
                                lemma_tx_set3(c0, h1, self.es@, q, m0, self.emitted@, i as int, e, data@);
                                lemma_qsize_bytes(q.update(i as int, e), g0 + 1);
                                lemma_bytes_update(q, i as int, e);
                                lemma_h3s_cost_values();
                                Budget::ask(b, 3 * (q[i as int].data.len() + data@.len()));
                            }
                            self.pend.set_data(i, nd);
                            proof {
                                lemma_path_one(q, self.pend.view());
                                crate::h3s_live::lemma_lag_set(q, i as int, self.pend.view()[i as int]);
                            }
                        },
                        None => {
                            let ghost q = self.pend.view();
                            let e = PEntry { id: 3, data, off: 0, fin };
                            proof {
                                let pe = pq_pv(e);
                                let w = q.push(pe);
                                assert forall|k: int| 0 <= k < w.len() implies h3s_entry_ok(
                                    c0,
                                    h1,
                                    self.es@,
                                    #[trigger] w[k].id,
                                    w[k].data.len(),
                                ) by {
                                    if k < q.len() {
                                        assert(w[k] == q[k]);
                                        assert(h3s_entry_ok(c0, h1, self.es@, q[k].id, q[k].data.len()));
                                    }
                                }
                                lemma_qsize_push(q, pe, g0 + 1);
                                lemma_pend_fits(c0, h1, self.es@, q, pe, g0 + 1);
                                lemma_order_push(q, pe);
                                lemma_ra_push(c0, h1, self.es@, q, pe, Seq::empty(), None);
                                lemma_tx_push3(c0, h1, self.es@, q, m0, self.emitted@, pe);
                            }
                            self.pend.push_new(e);
                            proof {
                                crate::h3s_live::lemma_lag_push(q, self.pend.view().last());
                                assert(q.push(self.pend.view().last()) =~= self.pend.view());
                                lemma_path_one(q, self.pend.view());
                            }
                        },
                    }
                },
                _ => {
                    proof {
                        assert(false);
                    }
                },
            }
        }
        proof {
            lemma_shut_queue(v0, vm, self.view());
        }
        // A new entry on a connection that has left Open could never be sent: dropped again.
        if !open && self.pend.len > n0 {
            let ghost g1 = *self;
            proof {
                self.conn.lemma_wf();
            }
            self.pend.pop_back();
            proof {
                assert(self.pend.view() =~= g1.pend.view().subrange(0, self.pend.view().len() as int));
                lemma_dropped_wf(g1, *self, 0);
                assert(self.pend.view() =~= p0);
                lemma_path_refl(p0);
                lemma_shut_queue(v0, g1.view(), self.view());
            }
        }
    }

    /// h3's GOAWAY (RFC 9114 §5.2), applied and flushed.
    pub fn shutdown(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<AppEvent>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_pump(0, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_shutdown(),
            final(self).wf(),
            final(self).live(),
            r.wf(),
            r.cap() == 0,
            h3s_step_shutdown(old(self).view(), final(self).view(), Seq::empty(), r@),
            pq_call(old(self).pend.view(), final(self).pend.view()),
            old(b).n() - final(b).n() <= x_h3s_pump(0, old(self).mem_len()),
    {
        let ghost v0 = self.view();
        proof {
            lemma_send_budget(self.mem_len());
            self.conn.lemma_wf();
            lemma_pump_kept_refl(v0.conn);
            lemma_path_refl(v0.pending);
            reveal(h3s_step_shutdown);
            reveal(h3s_shut_h3);
        }
        tick(Tracked(b), 1);
        let ev: CapVec<AppEvent> = CapVec::new(0);
        if self.started && self.goaways < 2 && !self.h3_closed {
            proof {
                lemma_conn_le_glue(0, self.mem_len());
            }
            let ph = self.conn.phase(Tracked(b));
            let open = matches!(ph, Phase::Open);
            self.goaway(open, Tracked(b));
        }
        let ghost vm = self.view();
        let ghost m = self.pend.view();
        let ghost c1 = self.conn.view();
        self.sweep_flush(Tracked(b));
        proof {
            assert(app_grew(Seq::empty(), ev@));
            let path = choose|path: Seq<Seq<SpecPending>>| #[trigger] pq_path(v0.pending, m, path);
            lemma_call_after(v0.pending, m, self.pend.view(), path);
            lemma_pump_kept_trans(self.conn.view(), c1, v0.conn);
            lemma_pump_kept_ensures(self.conn.view(), v0.conn);
            lemma_table_stood(v0.conn, self.conn.view());
            lemma_pump_on(self.conn.view(), v0.conn);
            let v1 = self.view();
            assert(h3s_ensures_shutdown(v0, v1, Seq::empty(), ev@));
            assert(v1.held == v0.held && v1.refused == v0.refused);
            assert(h3s_h3_called(v0.h3, v1.h3));
            assert(v1.started ==> h3s_h3_told(v1.h3));
            if v0.started && !h3s_h3_told(v0.h3) {
                let id = goaway_id(v0.h3.v_highest_accepted(), Seq::empty());
                assert(v1.v_emitted(3) == v0.v_emitted(3) + h3s_goaway_bytes(id as u64));
            }
            assert forall|j: u64| j != 3 implies #[trigger] v1.v_emitted(j) == v0.v_emitted(j) by {
                assert(vm.v_emitted(j) == v0.v_emitted(j));
            }
        }
        ev
    }
}

} // verus!
