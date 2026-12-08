//! Rulings H34F-R16 and H34F-R17: the pending queue's link to h3 and to the transport, which makes `apply_one`'s write
//! always fit (no close on a full queue; RCA docs/rca/h3s-queue-exhaustion.md).
//!
//! - Every entry is our control stream's, after its preamble (h3 writes stream 3 no more), or a request stream's that
//!   the glue has not released (H34F-R17: the release waits for the queue), so the transport still holds it: the
//!   entries lie in the peer room plus stream 3, at most `MAX_LOCAL_STREAMS + 1` of the `H3S_PENDING_CAP` slots.
//! - A request stream's entry is one h3 will not write again: h3 tracks it with no FIN seen and it is `h3_quiet`
//!   (`h3_quiet_open`), or its receiving part ended and no event of it is held (`h3s_drained`), so h3 is never fed it
//!   again. The batch being fed holds no event of a drained entry's stream (`h3s_batch_pend`).
//! - Every entry is one of h3's own writes, at most `h3_answer_write_max` bytes, so the queue's bytes stay far below
//!   `H3S_PENDING_BYTES`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecPending;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::h3s_pending_bytes;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_peer_inv, conn_release_step};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_ended::conn_ended;
use crate::h3s_g1::*;
use crate::h3s_queue::*;
use crate::h3_server_api::*;
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{event_views, ends_stream, recv_events_ok};
#[cfg(verus_keep_ghost)]
use crate::streams::{ev_pushed, ev_appended, peer_rx, release_step, rx_event_id, rx_of, Streams, MAX_LOCAL_STREAMS};
#[cfg(verus_keep_ghost)]
use h3::api::{h3_answer_write_max, h3_quiet, h3_inv};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_wtgt::h3_quiet_open;
use h3::api_spec::h3_view::SpecH3;

verus! {

/// Stream `s`'s receiving part ended (in `es`, the streams' last state) and the connection holds none of its events.
pub open spec fn h3s_drained(c: SpecConn, es: Option<Streams>, s: u64) -> bool {
    &&& es is Some
    &&& es->0.rx_ended(s)
    &&& rx_of(event_views(c.streams.events), s).len() == 0
}

/// A request stream's entry: unreleased and under the peer limit (so in the peer room), and h3 will not write it again.
pub open spec fn h3s_req_entry(c: SpecConn, h: SpecH3, es: Option<Streams>, s: u64) -> bool {
    &&& es is Some
    &&& !es->0.is_released(s)
    &&& s / 4 < es->0.peer_limit(true)
    &&& h.v_closed() || h3_quiet_open(h, s) || h3s_drained(c, es, s)
}

/// One entry, on stream `s` with `len` bytes.
pub open spec fn h3s_entry_ok(c: SpecConn, h: SpecH3, es: Option<Streams>, s: u64, len: nat) -> bool {
    &&& len <= h3_answer_write_max()
    &&& s == 3 || s % 4 == 0
    &&& s == 3 ==> h3_quiet(h, 3)
    &&& s % 4 == 0 ==> h3s_req_entry(c, h, es, s)
}

/// Every entry of the queue `p` (a `wf` conjunct of the glue).
pub open spec fn h3s_pend_ok(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>) -> bool {
    forall|i: int| 0 <= i < p.len() ==> h3s_entry_ok(c, h, es, #[trigger] p[i].id, p[i].data.len())
}

/// The batch `rest` holds no event of a request entry's stream unless h3 tracks it with no FIN seen.
pub open spec fn h3s_batch_pend(h: SpecH3, p: Seq<SpecPending>, rest: Seq<SpecStreamEvent>) -> bool {
    forall|i: int|
        0 <= i < p.len() && (#[trigger] p[i]).id % 4 == 0 && !h.v_closed() && !h3_quiet_open(h, p[i].id) ==> rx_of(
            rest,
            p[i].id,
        ).len() == 0
}

// =============================================================================
// The queue's room
// =============================================================================

/// Distinct entries that all hold: at most the peer room and stream 3.
pub proof fn lemma_pend_count(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_pend_ok(c, h, es, p),
        pq_ids_distinct(p),
        es matches Some(s) ==> s.wf(),
    ensures
        p.len() <= MAX_LOCAL_STREAMS + 1,
{
    let ids = p.map_values(|e: SpecPending| e.id);
    assert(ids.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < ids.len() && 0 <= j < ids.len() && i != j implies ids[i] != ids[j] by {
            if ids[i] == ids[j] {
                assert(pq_same(p, i, j));
            }
        }
    }
    ids.unique_seq_to_set();
    let room = match es {
        Some(s) => s.peer_room(true),
        None => Set::<u64>::empty(),
    };
    if let Some(s) = es {
        s.lemma_peer_room();
        s.lemma_removed_released();
    }
    let r3 = room.insert(3);
    assert(ids.to_set().subset_of(r3)) by {
        assert forall|x: u64| ids.to_set().contains(x) implies r3.contains(x) by {
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
            assert(h3s_entry_ok(c, h, es, p[i].id, p[i].data.len()));
            if x != 3 {
                let s = es->0;
                assert(s.peer_room(true).contains(x));
            }
        }
    }
    vstd::set_lib::lemma_len_subset(ids.to_set(), r3);
}

/// Each entry holds at most an answer's bytes, so the queue at most that per entry.
pub proof fn lemma_pend_bytes(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_pend_ok(c, h, es, p),
    ensures
        h3s_pending_bytes(p) <= h3_answer_write_max() * p.len(),
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies h3s_entry_ok(c, h, es, #[trigger] q[i].id, q[i].data.len()) by {
            assert(q[i] == p[i]);
        }
        lemma_pend_bytes(c, h, es, q);
        assert(h3s_entry_ok(c, h, es, p[p.len() - 1].id, p[p.len() - 1].data.len()));
        assert(h3_answer_write_max() * p.len() == h3_answer_write_max() * q.len() + h3_answer_write_max()) by (nonlinear_arith)
            requires p.len() == q.len() + 1;
    }
}

/// A new entry on a stream no entry has, where both the queue's entries and the new one hold: it fits, in slots and in
/// bytes (`apply_one`'s write).
pub proof fn lemma_pend_fits(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, e: SpecPending)
    requires
        h3s_pend_ok(c, h, es, p.push(e)),
        pq_ids_distinct(p),
        !pq_has(p, e.id),
        es matches Some(s) ==> s.wf(),
    ensures
        p.len() < H3S_PENDING_CAP,
        h3s_pending_bytes(p) + e.data.len() <= H3S_PENDING_BYTES,
{
    let q = p.push(e);
    assert forall|a: int, b: int| 0 <= a < q.len() && 0 <= b < q.len() && #[trigger] pq_same(q, a, b) implies a == b by {
        if a < p.len() && b < p.len() {
            assert(pq_same(p, a, b));
        } else if a < p.len() {
            assert(p[a].id == e.id);
        } else if b < p.len() {
            assert(p[b].id == e.id);
        }
    }
    lemma_pend_count(c, h, es, q);
    lemma_pend_bytes(c, h, es, q);
    lemma_bytes_push(p, e);
    crate::h3_server_compose::lemma_h3_peer_streams();
    assert(MAX_LOCAL_STREAMS == 100);
}

// =============================================================================
// Keeping the link
// =============================================================================

/// Some entry of `p` is `e`'s stream with `e`'s data.
pub open spec fn pq_in(p: Seq<SpecPending>, e: SpecPending) -> bool {
    exists|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == e.id && p[k].data == e.data
}

/// The entries of `q` are entries of `p` (by stream and data).
pub open spec fn pq_within(p: Seq<SpecPending>, q: Seq<SpecPending>) -> bool {
    forall|j: int| 0 <= j < q.len() ==> pq_in(p, #[trigger] q[j])
}

/// Two views of one stream's events: its receiving part ended in one exactly when in the other.
pub proof fn lemma_ended_same(s0: Streams, s1: Streams, x: u64)
    requires
        s0.wf(),
        s1.wf(),
        s1.rx_spec(x).events == s0.rx_spec(x).events,
    ensures
        s1.rx_ended(x) == s0.rx_ended(x),
{
    s0.lemma_rx_history();
    s1.lemma_rx_history();
    assert(recv_events_ok(s0.rx_spec(x).events, x) && recv_events_ok(s1.rx_spec(x).events, x));
}

/// Fewer or rewritten-offset entries keep the link.
pub proof fn lemma_pend_within(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, q: Seq<SpecPending>, rest: Seq<SpecStreamEvent>)
    requires
        pq_within(p, q),
    ensures
        h3s_pend_ok(c, h, es, p) ==> h3s_pend_ok(c, h, es, q),
        h3s_batch_pend(h, p, rest) ==> h3s_batch_pend(h, q, rest),
{
    if h3s_pend_ok(c, h, es, p) {
        assert forall|j: int| 0 <= j < q.len() implies h3s_entry_ok(c, h, es, #[trigger] q[j].id, q[j].data.len()) by {
            assert(pq_in(p, q[j]));
            let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == q[j].id && p[i].data == q[j].data;
            assert(h3s_entry_ok(c, h, es, p[i].id, p[i].data.len()));
        }
    }
    if h3s_batch_pend(h, p, rest) {
        assert forall|j: int|
            0 <= j < q.len() && (#[trigger] q[j]).id % 4 == 0 && !h.v_closed() && !h3_quiet_open(h, q[j].id) implies rx_of(
            rest,
            q[j].id,
        ).len() == 0 by {
            assert(pq_in(p, q[j]));
            let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == q[j].id && p[i].data == q[j].data;
            assert(p[i].id % 4 == 0);
        }
    }
}

/// `remove_id`'s swap keeps the entries within.
pub proof fn lemma_within_swapped(p: Seq<SpecPending>, q: Seq<SpecPending>, i: int)
    requires
        0 <= i < p.len(),
        pq_swapped(p, q, i),
    ensures
        pq_within(p, q),
{
    assert forall|j: int| 0 <= j < q.len() implies pq_in(p, #[trigger] q[j]) by {
        let k = pq_src(j, i, p.len() - 1);
        assert(q[j] == p[k]);
        assert(0 <= k < p.len());
        assert(p[k].id == q[j].id && p[k].data == q[j].data);
    }
}

/// `set_off` keeps the entries within.
pub proof fn lemma_within_update(p: Seq<SpecPending>, i: int, off: nat)
    requires
        0 <= i < p.len(),
    ensures
        pq_within(p, p.update(i, SpecPending { off, ..p[i] })),
{
    let q = p.update(i, SpecPending { off, ..p[i] });
    assert forall|j: int| 0 <= j < q.len() implies pq_in(p, #[trigger] q[j]) by {
        assert(p[j].id == q[j].id && p[j].data == q[j].data);
    }
}

/// A connection op's streams step keeps a request entry: the released set and the receive histories of ended streams
/// are kept (a terminal history takes no more events), and the limits do not fall.
proof fn lemma_req_entry_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, s: u64)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        h3s_req_entry(c0, h, es, s),
    ensures
        h3s_req_entry(c1, h, h3s_es_next(c0, c1, es), s),
{
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v1 == v0 + n);
    lemma_rx_of_add(v0, n, s);
    let st0 = es->0;
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            assert(st0 == s0);
            lemma_req_entry_rx(c0, c1, h, es, s, s0, s1, n);
        },
        (Some(s0), None) => {
            assert(exists|s1: Streams| s1.wf() && #[trigger] peer_rx(s0, s1, n));
            let s1 = choose|s1: Streams| s1.wf() && peer_rx(s0, s1, n);
            assert(h3s_es_next(c0, c1, es) == Some(s1));
            lemma_req_entry_rx(c0, c1, h, es, s, s0, s1, n);
        },
        (None, Some(s1)) => {
            assert(es is None);
        },
        (None, None) => {
            assert(n.len() == 0);
            assert(v1 =~= v0);
        },
    }
}

/// `lemma_req_entry_step` for one `peer_rx` step from `s0` to `s1`.
proof fn lemma_req_entry_rx(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, s: u64, s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>)
    requires
        es == Some(s0),
        s0.wf(),
        s1.wf(),
        peer_rx(s0, s1, n),
        n == ev_pushed(c0.streams.events, c1.streams.events),
        ev_appended(c0.streams.events, c1.streams.events),
        h3s_req_entry(c0, h, es, s),
    ensures
        h3s_req_entry(c1, h, Some(s1), s),
{
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v1 == v0 + n);
    lemma_rx_of_add(v0, n, s);
    assert(s1.is_released(s) == s0.is_released(s));
    assert(s1.peer_limit(true) >= s0.peer_limit(true));
    if h3s_drained(c0, es, s) {
        lemma_terminal_final(s0, s1, n, s);
        assert(s1.rx_spec(s).events == s0.rx_spec(s).events + rx_of(n, s));
        assert(rx_of(n, s) =~= Seq::<SpecStreamEvent>::empty());
        assert(s1.rx_spec(s).events =~= s0.rx_spec(s).events);
        lemma_ended_same(s0, s1, s);
        assert(rx_of(v1, s).len() == 0);
        assert(h3s_drained(c1, Some(s1), s));
    }
}

/// A connection op with `h3s_rx_step` keeps the link (`lemma_es_step`'s partner).
pub proof fn lemma_pend_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        h3s_pend_ok(c0, h, es, p),
    ensures
        h3s_pend_ok(c1, h, h3s_es_next(c0, c1, es), p),
{
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c1, h, h3s_es_next(c0, c1, es), #[trigger] p[i].id, p[i].data.len()) by {
        assert(h3s_entry_ok(c0, h, es, p[i].id, p[i].data.len()));
        if p[i].id % 4 == 0 {
            lemma_req_entry_step(c0, c1, h, es, p[i].id);
        }
    }
}

/// `lemma_es_step` and `lemma_pend_step` together: what each connection op of the glue proves.
pub proof fn lemma_g_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        h3s_pend_ok(c0, h, es, p),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, es)),
        h3s_pend_ok(c1, h, h3s_es_next(c0, c1, es), p),
{
    lemma_es_step(c0, c1, h, es);
    lemma_pend_step(c0, c1, h, es, p);
}

/// `lemma_es_same` and the link: an op that leaves the streams alone.
pub proof fn lemma_g_same(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, es),
        c1.streams == c0.streams,
        conn_ended(c0) ==> conn_ended(c1),
        h3s_pend_ok(c0, h, es, p),
    ensures
        h3s_es_inv(c1, h, es),
        h3s_pend_ok(c1, h, es, p),
{
    lemma_es_same(c0, c1, h, es);
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c1, h, es, #[trigger] p[i].id, p[i].data.len()) by {
        assert(h3s_entry_ok(c0, h, es, p[i].id, p[i].data.len()));
    }
}

/// A release of stream `id`, which no entry is on, keeps the link: only `id` joins the released set, and no history
/// changes.
pub proof fn lemma_pend_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, id: u64)
    requires
        conn_release_step(c0, c1, id),
        conn_peer_inv(c1),
        c1.streams.events == c0.streams.events,
        h3s_link(c0, es),
        h3s_pend_ok(c0, h, es, p),
        !pq_has(p, id),
    ensures
        h3s_pend_ok(c1, h, h3s_es_next(c0, c1, es), p),
{
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c1, h, h3s_es_next(c0, c1, es), #[trigger] p[i].id, p[i].data.len()) by {
        let s = p[i].id;
        assert(h3s_entry_ok(c0, h, es, s, p[i].data.len()));
        assert(s != id);
        if s % 4 == 0 {
            match (c0.streams.streams, c1.streams.streams) {
                (Some(s0), Some(s1)) => {
                    assert(release_step(s0, s1, id));
                    assert(s1.rx_spec(s).events == s0.rx_spec(s).events);
                    lemma_ended_same(s0, s1, s);
                    assert(s1.is_released(s) == s0.is_released(s));
                },
                _ => {},
            }
        }
    }
}

/// The glue releases stream `id` outside a batch: the stream h3 no longer tracks, whose receiving part ended with no
/// event held (`h3s_drained`). The connection's `release` step keeps the glue's invariant (`lemma_es_release`'s form
/// for `flush`, where the terminal event was fed earlier).
pub proof fn lemma_es_release_drained(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, id: u64)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
        c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open,
        h3s_drained(c0, es, id),
        !h3s_tracks(h, id),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, es)),
{
    let s0 = es->0;
    let v = event_views(c0.streams.events);
    match c1.streams.streams {
        Some(s1) => {
            assert(c0.streams.streams == Some(s0));
            assert(release_step(s0, s1, id));
            s0.lemma_rx_history();
            s1.lemma_rx_history();
            assert(h3s_es_next(c0, c1, es) == Some(s1));
            assert(s0.rx_ended(id));
            assert(s1.rx_spec(id).events == s0.rx_spec(id).events);
            lemma_ended_same(s0, s1, id);
            assert forall|x: u64| #[trigger] s1.is_released(x) implies s1.rx_ended(x) by {
                assert(s1.is_released(x) == (s0.is_released(x) || (x == id && (id % 4 == 0 || id % 4 == 2)
                    && s0.rx_live(id))));
                if x != id {
                    assert(s0.is_released(x));
                    assert(s0.rx_ended(x));
                    assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
                    assert(recv_events_ok(s0.rx_spec(x).events, x) && recv_events_ok(s1.rx_spec(x).events, x));
                    assert(s0.rx_spec(x).events.len() > 0 && ends_stream(s0.rx_spec(x).events.last()));
                    assert(s1.rx_ended(x));
                }
            }
            if !h.v_closed() {
                assert forall|x: u64| #[trigger] h3s_tracks(h, x) implies !s1.is_released(x) && x / 4 < s1.peer_limit(x % 4 == 0) by {
                    assert(x != id);
                    assert(!s0.is_released(x));
                }
                assert(h3s_g1_core(h, Some(s1)));
            }
            assert forall|k: int| 0 <= k < v.len() implies #[trigger] h3s_held_one(s1, v[k]) by {
                assert(h3s_held_one(s0, v[k]));
                if let Some(x) = rx_event_id(v[k]) {
                    if x == id {
                        lemma_rx_of_nonempty(v, k, id);
                    }
                }
            }
            assert forall|x: u64| #[trigger] h3s_suf_one(s1, v, x) by {
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
                assert(h3s_suf_one(s0, v, x));
            }
            assert(h3s_link(c1, Some(s1)));
        },
        None => {
            assert(c0.streams.streams is None);
            assert(h3s_es_next(c0, c1, es) == es);
        },
    }
}

/// The batch: `rest[0]` is stream `id`'s terminal event, so its receiving part ended and no later event of the batch is
/// its.
pub proof fn lemma_batch_terminal(es: Option<Streams>, rest: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_batch_ok(es, rest),
        es matches Some(s) ==> s.wf(),
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
        ends_stream(rest[0]),
    ensures
        es is Some,
        es->0.rx_ended(id),
        rx_of(rest.skip(1), id).len() == 0,
{
    let s0 = es->0;
    s0.lemma_rx_history();
    lemma_rx_of_add(rest.take(1), rest.skip(1), id);
    assert(rest.take(1) + rest.skip(1) =~= rest);
    let r = rx_of(rest, id);
    let r1 = rx_of(rest.skip(1), id);
    assert(rest.take(1).drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(rest.take(1).last() == rest[0]);
    assert(rx_of(Seq::<SpecStreamEvent>::empty(), id) =~= Seq::<SpecStreamEvent>::empty());
    assert(rx_of(rest.take(1), id) =~= seq![rest[0]]);
    assert(r =~= seq![rest[0]] + r1);
    let hh = s0.rx_spec(id).events;
    assert(h3s_suf_one(s0, rest, id));
    let q = hh.len() - r.len();
    assert(hh.subrange(q, hh.len() as int)[0] == r[0]);
    assert(hh[q] == rest[0]);
    assert(recv_events_ok(hh, id));
    assert(q == hh.len() - 1);
}

/// The batch minus its first event: a stream's events there are at most its events in the batch.
pub proof fn lemma_rx_of_skip(rest: Seq<SpecStreamEvent>, x: u64)
    requires
        rest.len() > 0,
    ensures
        rx_of(rest.skip(1), x).len() <= rx_of(rest, x).len(),
        rx_event_id(rest[0]) != Some(x) ==> rx_of(rest.skip(1), x) == rx_of(rest, x),
{
    lemma_rx_of_add(rest.take(1), rest.skip(1), x);
    assert(rest.take(1) + rest.skip(1) =~= rest);
    assert(rest.take(1).drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(rest.take(1).last() == rest[0]);
    assert(rx_of(Seq::<SpecStreamEvent>::empty(), x) =~= Seq::<SpecStreamEvent>::empty());
    if rx_event_id(rest[0]) != Some(x) {
        assert(rx_of(rest.take(1), x) =~= Seq::<SpecStreamEvent>::empty());
        assert(rx_of(rest, x) =~= rx_of(rest.skip(1), x));
    }
}

/// A batch event names stream `id`: a request entry on `id` is not drained-only, since its events are held.
pub proof fn lemma_batch_has(rest: Seq<SpecStreamEvent>, id: u64)
    requires
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
    ensures
        rx_of(rest, id).len() > 0,
{
    lemma_rx_of_nonempty(rest, 0, id);
}

} // verus!
