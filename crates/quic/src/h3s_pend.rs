//! Rulings H34F-R16 and H34F-R17: the pending queue's link to h3 and to the transport, which makes `apply_one`'s write
//! always fit (no close on a full queue; RCA docs/rca/2026-12-08-h3s-queue-exhaustion.md).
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

#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api_spec::h3s_view::pend_live;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecPending;
#[cfg(verus_keep_ghost)]
use crate::h3s_resets::{lemma_resets_kept, resets_ok};
#[cfg(verus_keep_ghost)]
use crate::h3s_why::{h3s_why, lemma_why_same};
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::h3s_pending_bytes;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_peer_inv, conn_poll_step, conn_release_step};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_ended::conn_ended;
#[cfg(verus_keep_ghost)]
use crate::h3s_ans::{ans_kept, ans_ok};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_quits::{lemma_quits_ended, lemma_quits_keep, quits_ok};
use crate::h3s_g1::*;
use crate::h3s_queue::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_relall::{h3s_own_all, h3s_rel_all};
use crate::h3_server_api::*;
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{event_views, ends_stream, recv_events_ok};
#[cfg(verus_keep_ghost)]
use crate::streams::{ev_pushed, ev_appended, peer_rx, poll_steps, release_step, rx_event_id, rx_of, rx_same_but_take, Streams, MAX_LOCAL_STREAMS};
#[cfg(verus_keep_ghost)]
use h3::api::{h3_answer_write_max, h3_fed_kept, h3_inv, h3_kept, h3_quiet, h3_writes_le, h3_writes_new, h3_writes_only, h3_written};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_wtgt::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::*;
use h3::conn::{Output, SpecOutput};
#[cfg(verus_keep_ghost)]
use h3::conn::outs_view;
use h3::api_spec::h3_view::SpecH3;

#[cfg(verus_keep_ghost)]
use crate::h3s_tx::{conn_tx_kept, h3s_tx_all, Emitted};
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
    &&& len <= H3S_PIECE_CAP
    &&& s == 3 || s % 4 == 0
    &&& s == 3 ==> h3_quiet(h, 3)
    &&& s % 4 == 0 ==> h3s_req_entry(c, h, es, s)
}

/// Every entry of the queue `p` (a `wf` conjunct of the glue).
pub open spec fn h3s_pend_ok(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>) -> bool {
    forall|i: int| 0 <= i < p.len() ==> h3s_entry_ok(c, h, es, #[trigger] p[i].id, p[i].data.len())
}

/// The batch `rest` holds no event of request stream `s` unless h3 tracks it with no FIN seen (or h3 closed).
pub open spec fn h3s_batch_one(h: SpecH3, s: u64, rest: Seq<SpecStreamEvent>) -> bool {
    s % 4 == 0 && !h.v_closed() && !h3_quiet_open(h, s) ==> rx_of(rest, s).len() == 0
}

/// `h3s_batch_one` for every entry: a drained entry's stream gets no more events from the batch being fed.
pub open spec fn h3s_batch_pend(h: SpecH3, p: Seq<SpecPending>, rest: Seq<SpecStreamEvent>) -> bool {
    forall|i: int| 0 <= i < p.len() ==> h3s_batch_one(h, (#[trigger] p[i]).id, rest)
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

// Ruling H34F5-R3: the queue's sizes. h3's own writes (peer events, `start`) are at most `h3_answer_write_max`; our
// control stream's entry holds its preamble and at most two GOAWAYs (`shutdown`, H34-R4); an application write
// (`send_response`, `send_body`) is at most `H3S_PIECE_CAP` and joins only an empty queue (else `Busy`), so at most one
// entry is over `h3s_small`.

/// The bound every entry but one keeps.
pub open spec fn h3s_small() -> nat {
    256
}

/// Our control stream's entry, after `g` GOAWAYs reached h3: its preamble write and `g` GOAWAY writes.
pub open spec fn h3s_ctrl_cap(g: nat) -> nat {
    76 + 64 * g
}

/// The queue's sizes (`wf`): stream 3's entry within `h3s_ctrl_cap(g)`, and at most one entry over `h3s_small`.
pub open spec fn h3s_qsize(p: Seq<SpecPending>, g: nat) -> bool {
    &&& forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == 3 ==> p[i].data.len() <= h3s_ctrl_cap(g)
    &&& forall|i: int, j: int|
        0 <= i < p.len() && 0 <= j < p.len() && i != j && (#[trigger] p[i]).data.len() > h3s_small() ==> (
        #[trigger] p[j]).data.len() <= h3s_small()
}

/// Entries all within `h3s_small`: at most that per entry.
proof fn lemma_bytes_small(p: Seq<SpecPending>)
    requires
        forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).data.len() <= h3s_small(),
    ensures
        h3s_pending_bytes(p) <= h3s_small() * p.len(),
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).data.len() <= h3s_small() by {
            assert(q[i] == p[i]);
        }
        lemma_bytes_small(q);
        assert(p[p.len() - 1].data.len() <= h3s_small());
        assert(h3s_small() * p.len() == h3s_small() * q.len() + h3s_small()) by (nonlinear_arith)
            requires p.len() == q.len() + 1;
    }
}

/// At most one entry over `h3s_small`, each within `H3S_PIECE_CAP`: the queue's bytes.
pub proof fn lemma_qsize_bytes(p: Seq<SpecPending>, g: nat)
    requires
        h3s_qsize(p, g),
        forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).data.len() <= H3S_PIECE_CAP,
    ensures
        h3s_pending_bytes(p) <= h3s_small() * p.len() + H3S_PIECE_CAP,
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.drop_last();
        let n = p.len() - 1;
        assert(p[n].data.len() <= H3S_PIECE_CAP);
        if p[n].data.len() > h3s_small() {
            assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).data.len() <= h3s_small() by {
                assert(q[i] == p[i]);
                assert(p[i].data.len() <= h3s_small());
            }
            lemma_bytes_small(q);
        } else {
            assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == 3 implies q[i].data.len() <= h3s_ctrl_cap(g) by {
                assert(q[i] == p[i]);
            }
            assert forall|i: int, j: int|
                0 <= i < q.len() && 0 <= j < q.len() && i != j && (#[trigger] q[i]).data.len() > h3s_small() implies (
                #[trigger] q[j]).data.len() <= h3s_small() by {
                assert(q[i] == p[i] && q[j] == p[j]);
            }
            assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).data.len() <= H3S_PIECE_CAP by {
                assert(q[i] == p[i]);
            }
            lemma_qsize_bytes(q, g);
        }
        assert(h3s_small() * p.len() == h3s_small() * q.len() + h3s_small()) by (nonlinear_arith)
            requires p.len() == q.len() + 1;
    }
}

/// Fewer entries keep the sizes (ids distinct, so two entries of `q` come from two of `p`).
pub proof fn lemma_qsize_within(p: Seq<SpecPending>, q: Seq<SpecPending>, g: nat)
    requires
        h3s_qsize(p, g),
        pq_within(p, q),
        pq_ids_distinct(q),
    ensures
        h3s_qsize(q, g),
{
    assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == 3 implies q[i].data.len() <= h3s_ctrl_cap(g) by {
        assert(pq_in(p, q[i]));
        let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == q[i].id && p[k].data == q[i].data;
    }
    assert forall|i: int, j: int|
        0 <= i < q.len() && 0 <= j < q.len() && i != j && (#[trigger] q[i]).data.len() > h3s_small() implies (
        #[trigger] q[j]).data.len() <= h3s_small() by {
        assert(pq_in(p, q[i]));
        assert(pq_in(p, q[j]));
        let a = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == q[i].id && p[k].data == q[i].data;
        let b = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == q[j].id && p[k].data == q[j].data;
        assert(!pq_same(q, i, j));
    }
}

/// A push of an entry within `h3s_small` (and, on stream 3, within the control cap) keeps the sizes.
pub proof fn lemma_qsize_push(p: Seq<SpecPending>, e: SpecPending, g: nat)
    requires
        h3s_qsize(p, g),
        e.data.len() <= h3s_small(),
        e.id == 3 ==> e.data.len() <= h3s_ctrl_cap(g),
    ensures
        h3s_qsize(p.push(e), g),
{
    let q = p.push(e);
    assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == 3 implies q[i].data.len() <= h3s_ctrl_cap(g) by {
        if i < p.len() {
            assert(q[i] == p[i]);
        }
    }
    assert forall|i: int, j: int|
        0 <= i < q.len() && 0 <= j < q.len() && i != j && (#[trigger] q[i]).data.len() > h3s_small() implies (
        #[trigger] q[j]).data.len() <= h3s_small() by {
        if i < p.len() && j < p.len() {
            assert(q[i] == p[i] && q[j] == p[j]);
        } else if i < p.len() {
            assert(q[j] == e);
        }
    }
}

/// A new entry on a stream no entry has, where both the queue's entries and the new one hold and the sizes hold with
/// it: it fits, in slots and in bytes (`apply_one`'s write, and the glue's application writes).
pub proof fn lemma_pend_fits(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, e: SpecPending, g: nat)
    requires
        h3s_pend_ok(c, h, es, p.push(e)),
        h3s_qsize(p.push(e), g),
        pq_ids_distinct(p),
        !pq_has(p, e.id),
        es matches Some(s) ==> s.wf(),
    ensures
        p.len() < H3S_PENDING_CAP,
        h3s_pending_bytes(p) + e.data.len() <= H3S_PENDING_BYTES,
        pq_ids_distinct(p.push(e)),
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
    assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).data.len() <= H3S_PIECE_CAP by {
        assert(h3s_entry_ok(c, h, es, q[i].id, q[i].data.len()));
    }
    lemma_qsize_bytes(q, g);
    lemma_bytes_push(p, e);
    crate::h3_server_compose::lemma_h3_peer_streams();
    assert(MAX_LOCAL_STREAMS == 100);
    assert(h3s_small() * q.len() <= 256 * 101) by (nonlinear_arith)
        requires q.len() <= 101, h3s_small() == 256;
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
        assert forall|j: int| 0 <= j < q.len() implies h3s_batch_one(h, (#[trigger] q[j]).id, rest) by {
            assert(pq_in(p, q[j]));
            let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == q[j].id && p[i].data == q[j].data;
            assert(h3s_batch_one(h, p[i].id, rest));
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

/// `pop_front` keeps the entries within.
pub proof fn lemma_within_skip1(p: Seq<SpecPending>)
    requires
        p.len() > 0,
    ensures
        pq_within(p, p.skip(1)),
{
    assert forall|j: int| 0 <= j < p.skip(1).len() implies pq_in(p, #[trigger] p.skip(1)[j]) by {
        assert(p.skip(1)[j] == p[j + 1]);
        assert(p[j + 1].id == p.skip(1)[j].id && p[j + 1].data == p.skip(1)[j].data);
    }
}

/// `rotate` keeps the entries within.
pub proof fn lemma_within_rotated(p: Seq<SpecPending>, off: nat)
    requires
        p.len() > 0,
    ensures
        pq_within(p, pq_rotated(p, off)),
{
    let q = pq_rotated(p, off);
    assert forall|j: int| 0 <= j < q.len() implies pq_in(p, #[trigger] q[j]) by {
        let k = if j == q.len() - 1 { 0 } else { j + 1 };
        assert(p[k].id == q[j].id && p[k].data == q[j].data);
    }
}

/// A queue is within itself.
pub proof fn lemma_within_refl(p: Seq<SpecPending>)
    ensures
        pq_within(p, p),
{
    assert forall|j: int| 0 <= j < p.len() implies pq_in(p, #[trigger] p[j]) by {
        assert(p[j].id == p[j].id && p[j].data == p[j].data);
    }
}

/// A connection op's streams step keeps a request entry: the released set and the receive histories of ended streams
/// are kept (a terminal history takes no more events), and the limits do not fall.
pub proof fn lemma_req_entry_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, s: u64)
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
        h3s_fin_ok(c0, h, es),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, es)),
        h3s_pend_ok(c1, h, h3s_es_next(c0, c1, es), p),
        h3s_fin_ok(c1, h, h3s_es_next(c0, c1, es)),
        ctrl_ready(es) ==> ctrl_ready(h3s_es_next(c0, c1, es)),
        // Ruling H3W-R18a: the release invariant, at any batch and exemption.
        forall|bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_rel_all(c0, h, es, p, bt, ex) ==> #[trigger] h3s_rel_all(c1, h, h3s_es_next(c0, c1, es), p, bt, ex),
        // What each request stream heard and was written on (`crate::h3s_ans`), at any batch.
        ans_kept(c0, es, c1, h3s_es_next(c0, c1, es)),
        forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>|
            ans_ok(c0, h, es, bt, em, hd) ==> #[trigger] ans_ok(c1, h, h3s_es_next(c0, c1, es), bt, em, hd),
        forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, ex: Option<u64>|
            ans_ok(c0, h, es, bt, em, hd) && quits_ok(c0, h, es, bt, em, hd, ex) ==> #[trigger] quits_ok(
                c1, h, h3s_es_next(c0, c1, es), bt, em, hd, ex,
            ),
        // Master clause A: the sent-bytes invariant, over an op that writes nothing.
        conn_tx_kept(c0, c1) ==> forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_tx_all(c0, h, es, p, em, bt, ex) ==> #[trigger] h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p, em, bt, ex),
{
    crate::h3s_ans::lemma_ans_step(c0, c1, h, es);
    assert forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>|
        ans_ok(c0, h, es, bt, em, hd) implies #[trigger] ans_ok(c1, h, h3s_es_next(c0, c1, es), bt, em, hd) by {
        crate::h3s_ans::lemma_ans_keep(c0, es, c1, h3s_es_next(c0, c1, es), h, bt, em, hd);
    }
    assert forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, ex: Option<u64>|
        ans_ok(c0, h, es, bt, em, hd) && quits_ok(c0, h, es, bt, em, hd, ex) implies #[trigger] quits_ok(
        c1, h, h3s_es_next(c0, c1, es), bt, em, hd, ex,
    ) by {
        lemma_quits_keep(c0, es, c1, h3s_es_next(c0, c1, es), h, bt, em, hd, ex);
    }
    if conn_tx_kept(c0, c1) {
        crate::h3s_tx::lemma_tx_step(c0, c1, h, es, p);
    }
    assert forall|bt: Seq<SpecStreamEvent>, ex: Option<u64>|
        h3s_rel_all(c0, h, es, p, bt, ex) implies #[trigger] h3s_rel_all(c1, h, h3s_es_next(c0, c1, es), p, bt, ex) by {
        crate::h3s_relall::lemma_ra_step(c0, c1, h, es, p, bt, ex);
    }
    lemma_es_step(c0, c1, h, es);
    lemma_pend_step(c0, c1, h, es, p);
    lemma_fin_step(c0, c1, h, es);
}

/// `lemma_es_same` and the link: an op that leaves the streams alone.
pub proof fn lemma_g_same(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, es),
        c1.streams == c0.streams,
        conn_ended(c0) ==> conn_ended(c1),
        h3s_pend_ok(c0, h, es, p),
        h3s_fin_ok(c0, h, es),
    ensures
        h3s_es_inv(c1, h, es),
        h3s_pend_ok(c1, h, es, p),
        h3s_fin_ok(c1, h, es),
        // Ruling H3W-R18a: the release invariant, at any batch and exemption.
        forall|bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_rel_all(c0, h, es, p, bt, ex) ==> #[trigger] h3s_rel_all(c1, h, es, p, bt, ex),
        // What each request stream heard and was written on (`crate::h3s_ans`), at any batch.
        ans_kept(c0, es, c1, es),
        forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>|
            ans_ok(c0, h, es, bt, em, hd) ==> #[trigger] ans_ok(c1, h, es, bt, em, hd),
        forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, ex: Option<u64>|
            ans_ok(c0, h, es, bt, em, hd) && quits_ok(c0, h, es, bt, em, hd, ex) ==> #[trigger] quits_ok(c1, h, es, bt, em, hd, ex),
        forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_tx_all(c0, h, es, p, em, bt, ex) ==> #[trigger] h3s_tx_all(c1, h, es, p, em, bt, ex),
        // The resets on record (`crate::h3s_resets`).
        resets_ok(c0) && c1.v_out_log() == c0.v_out_log() && (c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open) ==> resets_ok(c1),
        // Why each stream of ours was reset (`crate::h3s_why`).
        forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) ==> #[trigger] h3s_why(c1, gs),
        // What waits in the queue is still worth its place (`crate::h3s_live`).
        forall|q: Seq<SpecPending>| pend_live(c0, q) ==> #[trigger] pend_live(c1, q),
{
    crate::h3s_live::lemma_resets_none(c0, c1);
    assert forall|q: Seq<SpecPending>| pend_live(c0, q) implies #[trigger] pend_live(c1, q) by {
        crate::h3s_live::lemma_live_same(c0, c1, q);
    }
    assert forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) implies #[trigger] h3s_why(c1, gs) by {
        lemma_why_same(c0, c1, gs);
    }
    if resets_ok(c0) && c1.v_out_log() == c0.v_out_log() && (c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open) {
        lemma_resets_kept(c0, c1);
    }
    crate::h3s_ans::lemma_ans_same(c0, c1, es);
    assert forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>|
        ans_ok(c0, h, es, bt, em, hd) implies #[trigger] ans_ok(c1, h, es, bt, em, hd) by {
        crate::h3s_ans::lemma_ans_keep(c0, es, c1, es, h, bt, em, hd);
    }
    assert forall|bt: Seq<SpecStreamEvent>, em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>, ex: Option<u64>|
        ans_ok(c0, h, es, bt, em, hd) && quits_ok(c0, h, es, bt, em, hd, ex) implies #[trigger] quits_ok(c1, h, es, bt, em, hd, ex) by {
        lemma_quits_keep(c0, es, c1, es, h, bt, em, hd, ex);
    }
    crate::h3s_tx::lemma_tx_same(c0, c1, h, es, p);
    assert forall|bt: Seq<SpecStreamEvent>, ex: Option<u64>|
        h3s_rel_all(c0, h, es, p, bt, ex) implies #[trigger] h3s_rel_all(c1, h, es, p, bt, ex) by {
        crate::h3s_relall::lemma_ra_same(c0, c1, h, es, p, bt, ex);
    }
    lemma_es_same(c0, c1, h, es);
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c1, h, es, #[trigger] p[i].id, p[i].data.len()) by {
        assert(h3s_entry_ok(c0, h, es, p[i].id, p[i].data.len()));
    }
}

/// N8: a retire that drops an ended connection's held events (`Connection::retire_one_rtt`) keeps the glue's
/// invariants: with no streams nothing is owed (`h3s_owed`), and with no event held every stream is drained.
pub proof fn lemma_g_clear(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, es),
        conn_ended(c0),
        conn_ended(c1),
        c1.streams.streams == c0.streams.streams,
        c1.streams.events.len() == 0,
        h3s_pend_ok(c0, h, es, p),
        h3s_fin_ok(c0, h, es),
    ensures
        h3s_es_inv(c1, h, es),
        h3s_pend_ok(c1, h, es, p),
        h3s_fin_ok(c1, h, es),
        h3s_rel_all(c0, h, es, p, Seq::empty(), None) ==> h3s_rel_all(c1, h, es, p, Seq::empty(), None),
        forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_tx_all(c0, h, es, p, em, bt, ex) ==> #[trigger] h3s_tx_all(c1, h, es, p, em, bt, ex),
        forall|em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>|
            ans_ok(c0, h, es, Seq::empty(), em, hd) ==> #[trigger] ans_ok(c1, h, es, Seq::empty(), em, hd),
        forall|em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>| #[trigger] quits_ok(c1, h, es, Seq::empty(), em, hd, None),
        // The resets on record (`crate::h3s_resets`).
        resets_ok(c0) && c1.v_out_log() == c0.v_out_log() && (c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open) ==> resets_ok(c1),
        // Why each stream of ours was reset (`crate::h3s_why`).
        forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) ==> #[trigger] h3s_why(c1, gs),
        // What waits in the queue is still worth its place (`crate::h3s_live`).
        forall|q: Seq<SpecPending>| pend_live(c0, q) ==> #[trigger] pend_live(c1, q),
{
    assert(crate::h3s_live::resets_new(c0, c1, None)) by {
        reveal(crate::h3s_live::resets_new);
    }
    assert forall|q: Seq<SpecPending>| pend_live(c0, q) implies #[trigger] pend_live(c1, q) by {
        crate::h3s_live::lemma_live_same(c0, c1, q);
    }
    assert forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) implies #[trigger] h3s_why(c1, gs) by {
        lemma_why_same(c0, c1, gs);
    }
    if resets_ok(c0) && c1.v_out_log() == c0.v_out_log() && (c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open) {
        lemma_resets_kept(c0, c1);
    }
    assert forall|em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>|
        ans_ok(c0, h, es, Seq::empty(), em, hd) implies #[trigger] ans_ok(c1, h, es, Seq::empty(), em, hd) by {
        crate::h3s_ans::lemma_ans_clear(c0, c1, h, es, em, hd);
    }
    assert forall|em: spec_fn(u64) -> Seq<u8>, hd: spec_fn(u64) -> Seq<u8>| #[trigger] quits_ok(c1, h, es, Seq::empty(), em, hd, None) by {
        lemma_quits_ended(c1, h, es, em, hd);
    }
    crate::h3s_tx::lemma_tx_clear(c0, c1, h, es, p);
    let e = event_views(c1.streams.events);
    assert(e =~= Seq::<SpecStreamEvent>::empty());
    assert forall|x: u64| #[trigger] rx_of(e, x) == Seq::<SpecStreamEvent>::empty() by {}
    reveal(h3s_own_all);
    if h3s_rel_all(c0, h, es, p, Seq::empty(), None) {
        crate::h3s_rxall::lemma_rx_clear(c0, c1, h, es);
    }
    if let Some(s) = es {
        assert forall|x: u64| #[trigger] h3s_suf_one(s, e, x) by {
            let hx = s.rx_spec(x).events;
            assert(hx.subrange(hx.len() as int, hx.len() as int) =~= Seq::<SpecStreamEvent>::empty());
        }
    }
    assert forall|x: u64| es is Some && es->0.rx_ended(x) implies #[trigger] h3s_drained(c1, es, x) by {}
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c1, h, es, #[trigger] p[i].id, p[i].data.len()) by {
        assert(h3s_entry_ok(c0, h, es, p[i].id, p[i].data.len()));
        if h3s_drained(c0, es, p[i].id) {
            assert(h3s_drained(c1, es, p[i].id));
        }
    }
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c1, es, x) by {
            assert(h3s_drained(c0, es, x));
        }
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
        h3s_fin_ok(c0, h, es),
        !h3s_tracks(h, id),
    ensures
        h3s_pend_ok(c1, h, h3s_es_next(c0, c1, es), p),
        h3s_fin_ok(c1, h, h3s_es_next(c0, c1, es)),
{
    lemma_fin_release(c0, c1, h, es, id);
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
        ctrl_ready(es) ==> ctrl_ready(h3s_es_next(c0, c1, es)),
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


/// Across `poll_stream_events` (`conn_poll_step`: only what was taken and the `StopSending` pendencies move, releases,
/// limits and receive histories kept) the ghost streams keep each stream's ended, released and limit facts.
pub proof fn lemma_poll_same(c0: SpecConn, c1: SpecConn, es: Option<Streams>, x: u64)
    requires
        h3s_link(c0, es),
        conn_poll_step(c0, c1),
    ensures
        (h3s_es_next(c0, c1, es) is Some) == (es is Some),
        es matches Some(s) ==> {
            let s1 = h3s_es_next(c0, c1, es)->0;
            &&& s1.rx_ended(x) == s.rx_ended(x)
            &&& s1.is_released(x) == s.is_released(x)
            &&& s1.peer_limit(true) == s.peer_limit(true)
        },
{
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(poll_steps(s0, s1, event_views(c0.streams.events)));
        assert(rx_same_but_take(s0.rx_spec(x), s1.rx_spec(x)));
    }
}

/// Across `poll_stream_events` (the streams take a `poll_steps`, no event is held after): the link holds, and the batch
/// taken holds no event of a drained entry's stream nor of a stream h3 has seen the FIN of (what `feed_all` requires).
pub proof fn lemma_pend_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_link(c0, es),
        conn_poll_step(c0, c1),
        c1.streams.events.len() == 0,
        h3s_pend_ok(c0, h, es, p),
        h3s_fin_ok(c0, h, es),
    ensures
        h3s_pend_ok(c1, h, h3s_es_next(c0, c1, es), p),
        h3s_batch_pend(h, p, event_views(c0.streams.events)),
        h3s_fin_ok(c1, h, h3s_es_next(c0, c1, es)),
        h3s_batch_fin(h, event_views(c0.streams.events)),
{
    let es1 = h3s_es_next(c0, c1, es);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v1.len() == 0);
    assert forall|x: u64| #[trigger] h3s_drained(c0, es, x) implies h3s_drained(c1, es1, x) && rx_of(v0, x).len() == 0 by {
        lemma_poll_same(c0, c1, es, x);
        assert(rx_of(v1, x) =~= Seq::<SpecStreamEvent>::empty());
    }
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c1, es1, x) by {
            assert(h3s_drained(c0, es, x));
        }
        assert forall|x: u64| #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen implies rx_of(v0, x).len()
            == 0 by {
            assert(h3s_drained(c0, es, x));
        }
    }
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c1, h, es1, #[trigger] p[i].id, p[i].data.len())
        && h3s_batch_one(h, p[i].id, v0) by {
        let x = p[i].id;
        assert(h3s_entry_ok(c0, h, es, x, p[i].data.len()));
        lemma_poll_same(c0, c1, es, x);
        if x % 4 == 0 && h3s_drained(c0, es, x) {
            assert(h3s_drained(c1, es1, x));
        }
    }
}

/// `lemma_es_poll`, `lemma_pend_poll` and the release invariant's carry (`lemma_ra_poll`) together: what `pump` proves
/// at its `poll_stream_events`, from `wf` (batch empty) to `wf_at(batch, None)` with the batch the events taken.
pub proof fn lemma_g_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, es),
        conn_poll_step(c0, c1),
        c1.streams.events.len() == 0,
        c1.streams.streams matches Some(s1) ==> s1.wf(),
        conn_ended(c0) ==> conn_ended(c1),
        h3s_pend_ok(c0, h, es, p),
        h3s_fin_ok(c0, h, es),
        h3s_rel_all(c0, h, es, p, Seq::empty(), None),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, es)),
        ctrl_ready(es) ==> ctrl_ready(h3s_es_next(c0, c1, es)),
        h3s_batch_ok(h3s_es_next(c0, c1, es), event_views(c0.streams.events)),
        h3s_pend_ok(c1, h, h3s_es_next(c0, c1, es), p),
        h3s_fin_ok(c1, h, h3s_es_next(c0, c1, es)),
        h3s_batch_pend(h, p, event_views(c0.streams.events)),
        h3s_batch_fin(h, event_views(c0.streams.events)),
        h3s_rel_all(c1, h, h3s_es_next(c0, c1, es), p, event_views(c0.streams.events), None),
        forall|em: Emitted|
            h3s_tx_all(c0, h, es, p, em, Seq::empty(), None) ==> #[trigger] h3s_tx_all(
                c1,
                h,
                h3s_es_next(c0, c1, es),
                p,
                em,
                event_views(c0.streams.events),
                None,
            ),
{
    assert forall|em: Emitted| h3s_tx_all(c0, h, es, p, em, Seq::empty(), None) implies #[trigger] h3s_tx_all(
        c1,
        h,
        h3s_es_next(c0, c1, es),
        p,
        em,
        event_views(c0.streams.events),
        None,
    ) by {
        crate::h3s_tx::lemma_tx_poll(c0, c1, h, es, p, em);
    }
    lemma_es_poll(c0, c1, h, es);
    lemma_pend_poll(c0, c1, h, es, p);
    crate::h3s_relall::lemma_ra_poll(c0, c1, h, es, p);
}

// =============================================================================
// h3's writes joining the queue
// =============================================================================

/// The write output `o`'s entry.
pub open spec fn h3s_out_entry(o: SpecOutput) -> SpecPending {
    SpecPending { id: o->StreamWrite_stream_id, data: o->StreamWrite_data, off: 0, fin: o->StreamWrite_fin }
}

/// A write output may join the queue `p`: no entry has its stream, its entry holds, and the batch `tail` holds no event
/// of its stream unless h3 tracks it with no FIN seen.
pub open spec fn h3s_write_ok(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    tail: Seq<SpecStreamEvent>,
    o: SpecOutput,
) -> bool {
    o is StreamWrite ==> {
        &&& !pq_has(p, o->StreamWrite_stream_id)
        &&& o->StreamWrite_data.len() <= h3_answer_write_max()
        &&& h3s_entry_ok(c, h, es, o->StreamWrite_stream_id, o->StreamWrite_data.len())
        &&& h3s_batch_one(h, o->StreamWrite_stream_id, tail)
    }
}

/// h3's outputs from `k` on: at most one write, and it may join the queue.
pub open spec fn h3s_outs_ok(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    tail: Seq<SpecStreamEvent>,
    o: Seq<SpecOutput>,
    k: int,
) -> bool {
    &&& forall|i: int, j: int|
        k <= i < o.len() && k <= j < o.len() && (#[trigger] o[i]) is StreamWrite && (#[trigger] o[j]) is StreamWrite
            ==> i == j
    &&& forall|i: int| k <= i < o.len() ==> h3s_write_ok(c, h, es, p, tail, #[trigger] o[i])
}

/// The write after output `k`, if any (else an output that is no write).
pub open spec fn h3s_next_write(o: Seq<SpecOutput>, k: int) -> SpecOutput {
    if exists|i: int| k < i < o.len() && (#[trigger] o[i]) is StreamWrite {
        o[choose|i: int| k < i < o.len() && (#[trigger] o[i]) is StreamWrite]
    } else {
        SpecOutput::CloseConnection { code: 0 }
    }
}

/// Output `k` may join, and so may the write after it, while `k` is no write.
pub proof fn lemma_outs_at(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, tail: Seq<SpecStreamEvent>, o: Seq<SpecOutput>, k: int)
    requires
        0 <= k < o.len(),
        h3s_outs_ok(c, h, es, p, tail, o, k),
    ensures
        h3s_write_ok(c, h, es, p, tail, o[k]),
        h3s_write_ok(c, h, es, p, tail, h3s_next_write(o, k)),
{
    if exists|i: int| k < i < o.len() && (#[trigger] o[i]) is StreamWrite {
        let i = choose|i: int| k < i < o.len() && (#[trigger] o[i]) is StreamWrite;
        assert(h3s_write_ok(c, h, es, p, tail, o[i]));
    }
}

/// After output `k` was carried out: when it was no write, the next write was kept; the outputs from `k + 1` on may
/// join.
pub proof fn lemma_outs_next(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    c1: SpecConn,
    es1: Option<Streams>,
    p1: Seq<SpecPending>,
    tail: Seq<SpecStreamEvent>,
    o: Seq<SpecOutput>,
    k: int,
)
    requires
        0 <= k < o.len(),
        h3s_outs_ok(c, h, es, p, tail, o, k),
        !(o[k] is StreamWrite) ==> h3s_write_ok(c1, h, es1, p1, tail, h3s_next_write(o, k)),
    ensures
        h3s_outs_ok(c1, h, es1, p1, tail, o, k + 1),
{
    assert forall|i: int| k + 1 <= i < o.len() implies h3s_write_ok(c1, h, es1, p1, tail, #[trigger] o[i]) by {
        if o[i] is StreamWrite {
            assert(!(o[k] is StreamWrite));
            assert(exists|j: int| k < j < o.len() && (#[trigger] o[j]) is StreamWrite);
            let j = choose|j: int| k < j < o.len() && (#[trigger] o[j]) is StreamWrite;
            assert(i == j);
        }
    }
}

/// No write in `o`: every output may join.
pub proof fn lemma_outs_no_w(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, tail: Seq<SpecStreamEvent>, o: Seq<SpecOutput>)
    requires
        no_w(o),
    ensures
        h3s_outs_ok(c, h, es, p, tail, o, 0),
{
}

/// A write joins the queue: the link, the batch's and the ids' invariants hold with its entry, and it fits.
pub proof fn lemma_write_push(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, tail: Seq<SpecStreamEvent>, o: SpecOutput, g: nat)
    requires
        h3s_pend_ok(c, h, es, p),
        h3s_qsize(p, g),
        h3s_batch_pend(h, p, tail),
        pq_ids_distinct(p),
        es matches Some(s) ==> s.wf(),
        o is StreamWrite,
        h3s_write_ok(c, h, es, p, tail, o),
    ensures
        h3s_pend_ok(c, h, es, p.push(h3s_out_entry(o))),
        h3s_batch_pend(h, p.push(h3s_out_entry(o)), tail),
        pq_ids_distinct(p.push(h3s_out_entry(o))),
        h3s_qsize(p.push(h3s_out_entry(o)), g),
        p.len() < H3S_PENDING_CAP,
        h3s_pending_bytes(p) + o->StreamWrite_data.len() <= H3S_PENDING_BYTES,
{
    let e = h3s_out_entry(o);
    let q = p.push(e);
    assert forall|i: int| 0 <= i < q.len() implies h3s_entry_ok(c, h, es, #[trigger] q[i].id, q[i].data.len())
        && h3s_batch_one(h, q[i].id, tail) by {
        if i < p.len() {
            assert(q[i] == p[i]);
            assert(h3s_entry_ok(c, h, es, p[i].id, p[i].data.len()));
            assert(h3s_batch_one(h, p[i].id, tail));
        }
    }
    lemma_qsize_push(p, e, g);
    lemma_pend_fits(c, h, es, p, e, g);
}

/// A connection op keeps a write's right to join (`lemma_pend_step` for the write not yet queued).
pub proof fn lemma_write_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, tail: Seq<SpecStreamEvent>, o: SpecOutput)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        h3s_write_ok(c0, h, es, p, tail, o),
    ensures
        h3s_write_ok(c1, h, h3s_es_next(c0, c1, es), p, tail, o),
{
    if o is StreamWrite && o->StreamWrite_stream_id % 4 == 0 {
        lemma_req_entry_step(c0, c1, h, es, o->StreamWrite_stream_id);
    }
}

/// Fewer entries keep a write's right to join.
pub proof fn lemma_write_within(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, q: Seq<SpecPending>, tail: Seq<SpecStreamEvent>, o: SpecOutput)
    requires
        pq_within(p, q),
        h3s_write_ok(c, h, es, p, tail, o),
    ensures
        h3s_write_ok(c, h, es, q, tail, o),
{
    if o is StreamWrite && pq_has(q, o->StreamWrite_stream_id) {
        let j = choose|j: int| 0 <= j < q.len() && (#[trigger] q[j]).id == o->StreamWrite_stream_id;
        assert(pq_in(p, q[j]));
        let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == q[j].id && p[i].data == q[j].data;
        assert(pq_has(p, o->StreamWrite_stream_id));
    }
}

// =============================================================================
// Feeding h3 one event
// =============================================================================

/// The batch's first event ends stream `id`: its entry (if any) is drained, and the rest of the batch holds none of
/// its events.
pub proof fn lemma_drained_terminal(c: SpecConn, h: SpecH3, es: Option<Streams>, rest: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_es_inv(c, h, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
        ends_stream(rest[0]),
    ensures
        h3s_drained(c, es, id),
        rx_of(rest.skip(1), id).len() == 0,
{
    lemma_batch_terminal(es, rest, id);
    assert(event_views(c.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    assert(rx_of(event_views(c.streams.events), id) =~= Seq::<SpecStreamEvent>::empty());
}

/// The batch's first event is the call's: its stream is held (unreleased, under the limit, a peer stream).
pub proof fn lemma_batch_head(es: Option<Streams>, rest: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
    ensures
        es is Some,
        !es->0.is_released(id),
        id / 4 < es->0.peer_limit(id % 4 == 0),
        id % 4 == 0 || id % 4 == 2,
        rx_of(rest, id).len() > 0,
{
    assert(h3s_held_one(es->0, rest[0]));
    lemma_rx_of_nonempty(rest, 0, id);
}

/// One entry, on stream `s`, through `on_stream_data(id, data, fin)`.
#[verifier::spinoff_prover]
proof fn lemma_feed_data_one(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<Output>,
    s: u64,
    len: nat,
)
    requires
        h3s_es_inv(c, h0, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        !h0.v_closed(),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_kept(h0, h1, id, fin),
        h3s_entry_ok(c, h0, es, s, len),
        h3s_batch_one(h0, s, rest),
    ensures
        h3s_entry_ok(c, h1, es, s, len),
        h3s_batch_one(h1, s, rest.skip(1)),
{
    if s == 3 {
        lemma_ctrl_quiet_kept(h0, h1, Seq::empty(), o1);
    } else if h3_quiet_open(h0, s) {
        if s == id && fin {
            lemma_drained_terminal(c, h0, es, rest, id);
        } else {
            lemma_open_kept_data(h0, h1, id, data, fin, o1, s);
        }
    } else {
        lemma_rx_of_skip(rest, s);
    }
}

/// `on_stream_data(id, data, fin)` keeps the link and the batch's invariant, and its write (on `id`, h3's own answer)
/// may join the queue.
pub proof fn lemma_feed_data(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<Output>,
)
    requires
        h3s_es_inv(c, h0, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        !h0.v_closed(),
        h3_inv(h0),
        h3s_pend_ok(c, h0, es, p),
        h3s_batch_pend(h0, p, rest),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_le(outs_view(o1), h3_answer_write_max()),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
        h3_kept(h0, h1, id, fin),
        h3_fed_kept(h0, h1, id, fin),
    ensures
        h3s_pend_ok(c, h1, es, p),
        h3s_batch_pend(h1, p, rest.skip(1)),
        h3s_outs_ok(c, h1, es, p, rest.skip(1), outs_view(o1), 0),
{
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c, h1, es, #[trigger] p[i].id, p[i].data.len())
        && h3s_batch_one(h1, p[i].id, rest.skip(1)) by {
        assert(h3s_entry_ok(c, h0, es, p[i].id, p[i].data.len()));
        assert(h3s_batch_one(h0, p[i].id, rest));
        lemma_feed_data_one(c, h0, h1, es, rest, id, data, fin, o1, p[i].id, p[i].data.len());
    }
    lemma_feed_data_write(c, h0, h1, es, p, rest, id, data, fin, o1);
}

/// `on_stream_data`'s write may join the queue.
proof fn lemma_feed_data_write(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<Output>,
)
    requires
        h3s_es_inv(c, h0, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        !h0.v_closed(),
        h3_inv(h0),
        h3s_pend_ok(c, h0, es, p),
        h3s_batch_pend(h0, p, rest),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_writes_le(outs_view(o1), h3_answer_write_max()),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_writes_only(outs_view(o1), id),
        h3_fed_kept(h0, h1, id, fin),
    ensures
        h3s_outs_ok(c, h1, es, p, rest.skip(1), outs_view(o1), 0),
{
    let a = outs_view(o1);
    assert forall|k: int| 0 <= k < a.len() implies h3s_write_ok(c, h1, es, p, rest.skip(1), #[trigger] a[k]) by {
        if a[k] is StreamWrite {
            assert(a[k]->StreamWrite_stream_id == id);
            assert(!h3_quiet(h0, id));
            assert(h3_written(a, id));
            lemma_batch_head(es, rest, id);
            assert(id % 4 == 0);
            if pq_has(p, id) {
                let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == id;
                assert(h3s_entry_ok(c, h0, es, p[i].id, p[i].data.len()));
                assert(h3s_batch_one(h0, p[i].id, rest));
            }
            if fin {
                lemma_drained_terminal(c, h0, es, rest, id);
            } else {
                lemma_open_after_write(h0, h1, id, data, fin, o1);
            }
        }
    }
}

/// One entry, on stream `s`, through `on_stream_reset(id, code)`.
proof fn lemma_feed_reset_one(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    code: u64, unread: bool,
    o1: Seq<Output>,
    s: u64,
    len: nat,
)
    requires
        h3s_es_inv(c, h0, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Reset { id, code }),
        !h0.v_closed(),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
        h3s_entry_ok(c, h0, es, s, len),
        h3s_batch_one(h0, s, rest),
    ensures
        h3s_entry_ok(c, h1, es, s, len),
        h3s_batch_one(h1, s, rest.skip(1)),
{
    if s == 3 {
        lemma_ctrl_quiet_kept(h0, h1, Seq::empty(), o1);
    } else if h3_quiet_open(h0, s) {
        if s == id {
            lemma_drained_terminal(c, h0, es, rest, id);
        } else {
            lemma_open_kept_reset(h0, h1, id, code, unread, o1, s);
        }
    } else {
        lemma_rx_of_skip(rest, s);
    }
}

/// `on_stream_reset` keeps the link and the batch's invariant, and writes nothing.
pub proof fn lemma_feed_reset(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    code: u64, unread: bool,
    o1: Seq<Output>,
)
    requires
        h3s_es_inv(c, h0, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Reset { id, code }),
        !h0.v_closed(),
        h3s_pend_ok(c, h0, es, p),
        h3s_batch_pend(h0, p, rest),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
    ensures
        h3s_pend_ok(c, h1, es, p),
        h3s_batch_pend(h1, p, rest.skip(1)),
        h3s_outs_ok(c, h1, es, p, rest.skip(1), outs_view(o1), 0),
{
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c, h1, es, #[trigger] p[i].id, p[i].data.len())
        && h3s_batch_one(h1, p[i].id, rest.skip(1)) by {
        assert(h3s_entry_ok(c, h0, es, p[i].id, p[i].data.len()));
        assert(h3s_batch_one(h0, p[i].id, rest));
        lemma_feed_reset_one(c, h0, h1, es, rest, id, code, unread, o1, p[i].id, p[i].data.len());
    }
    lemma_stream_reset_no_w(h0, h1, id, code, unread, o1);
    lemma_outs_no_w(c, h1, es, p, rest.skip(1), outs_view(o1));
}

/// One entry, on stream `s`, through `on_stop_sending(id, code)`.
proof fn lemma_feed_stop_one(
    h0: SpecH3,
    h1: SpecH3,
    c: SpecConn,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    code: u64,
    o1: Seq<Output>,
    s: u64,
    len: nat,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::StopSending { id, code }),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_kept(h0, h1, id, false),
        h3s_entry_ok(c, h0, es, s, len),
        h3s_batch_one(h0, s, rest),
    ensures
        h3s_entry_ok(c, h1, es, s, len),
        h3s_batch_one(h1, s, rest.skip(1)),
{
    lemma_rx_of_skip(rest, s);
    if s == 3 {
        lemma_ctrl_quiet_kept(h0, h1, Seq::empty(), o1);
    } else if h3_quiet_open(h0, s) {
        lemma_open_kept_stop(h0, h1, id, code, o1, s);
    }
}

/// `on_stop_sending` keeps the link and the batch's invariant, and writes nothing.
pub proof fn lemma_feed_stop(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    code: u64,
    o1: Seq<Output>,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::StopSending { id, code }),
        h3s_pend_ok(c, h0, es, p),
        h3s_batch_pend(h0, p, rest),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        h3_writes_new(h0, h1, outs_view(o1)),
        h3_kept(h0, h1, id, false),
    ensures
        h3s_pend_ok(c, h1, es, p),
        h3s_batch_pend(h1, p, rest.skip(1)),
        h3s_outs_ok(c, h1, es, p, rest.skip(1), outs_view(o1), 0),
{
    assert forall|i: int| 0 <= i < p.len() implies h3s_entry_ok(c, h1, es, #[trigger] p[i].id, p[i].data.len())
        && h3s_batch_one(h1, p[i].id, rest.skip(1)) by {
        assert(h3s_entry_ok(c, h0, es, p[i].id, p[i].data.len()));
        assert(h3s_batch_one(h0, p[i].id, rest));
        lemma_feed_stop_one(h0, h1, c, es, rest, id, code, o1, p[i].id, p[i].data.len());
    }
    lemma_stop_sending_no_w(h0, h1, id, code, o1);
    lemma_outs_no_w(c, h1, es, p, rest.skip(1), outs_view(o1));
}

/// A skipped call (h3 unchanged): the batch's invariant moves on to the rest of the batch.
pub proof fn lemma_feed_skip(h: SpecH3, p: Seq<SpecPending>, rest: Seq<SpecStreamEvent>)
    requires
        rest.len() > 0,
        h3s_batch_pend(h, p, rest),
    ensures
        h3s_batch_pend(h, p, rest.skip(1)),
{
    assert forall|i: int| 0 <= i < p.len() implies h3s_batch_one(h, (#[trigger] p[i]).id, rest.skip(1)) by {
        assert(h3s_batch_one(h, p[i].id, rest));
        lemma_rx_of_skip(rest, p[i].id);
    }
}


// =============================================================================
// Ruling H34F-R18: a stream h3 has seen the FIN of is drained
// =============================================================================

/// Every request stream h3 tracks whose FIN it has seen is drained: its receiving part ended and no event of it is held
/// (so a STOP_SENDING at which h3 drops it can release it).
pub open spec fn h3s_fin_ok(c: SpecConn, h: SpecH3, es: Option<Streams>) -> bool {
    !h.v_closed() ==> forall|x: u64|
        #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen ==> x % 4 == 0 && h3s_drained(c, es, x)
}

/// The batch being fed holds no event of a stream h3 has seen the FIN of.
pub open spec fn h3s_batch_fin(h: SpecH3, rest: Seq<SpecStreamEvent>) -> bool {
    !h.v_closed() ==> forall|x: u64|
        #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen ==> rx_of(rest, x).len() == 0
}

/// A connection op with `h3s_rx_step` keeps `h3s_fin_ok` (a drained stream is an entry-like stream h3 tracks: G1 puts
/// it in the room, and `lemma_req_entry_step` keeps it drained).
pub proof fn lemma_fin_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        h3s_fin_ok(c0, h, es),
    ensures
        h3s_fin_ok(c1, h, h3s_es_next(c0, c1, es)),
{
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c1, h3s_es_next(c0, c1, es), x) by {
            assert(h3s_tracks(h, x));
            assert(h3s_g1_core(h, es));
            if es is None {
                assert(!h3s_tracks(h, x));
            }
            assert(h3s_req_entry(c0, h, es, x));
            lemma_req_entry_step(c0, c1, h, es, x);
        }
    }
}

/// A release keeps a drained stream other than the one released drained.
proof fn lemma_drained_release(c0: SpecConn, c1: SpecConn, es: Option<Streams>, id: u64, x: u64)
    requires
        conn_release_step(c0, c1, id),
        conn_peer_inv(c1),
        c1.streams.events == c0.streams.events,
        h3s_link(c0, es),
        h3s_drained(c0, es, x),
    ensures
        h3s_drained(c1, h3s_es_next(c0, c1, es), x),
{
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            assert(release_step(s0, s1, id));
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            lemma_ended_same(s0, s1, x);
        },
        _ => {},
    }
}

/// A release of a stream h3 does not track keeps `h3s_fin_ok`.
pub proof fn lemma_fin_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, id: u64)
    requires
        conn_release_step(c0, c1, id),
        conn_peer_inv(c1),
        c1.streams.events == c0.streams.events,
        h3s_link(c0, es),
        h3s_fin_ok(c0, h, es),
        !h3s_tracks(h, id),
    ensures
        h3s_fin_ok(c1, h, h3s_es_next(c0, c1, es)),
{
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c1, h3s_es_next(c0, c1, es), x) by {
            lemma_drained_release(c0, c1, es, id, x);
        }
    }
}

/// A release of stream `id`, of which the batch `r` holds no event, keeps the batch held and a suffix.
pub proof fn lemma_batch_release(c0: SpecConn, c1: SpecConn, es: Option<Streams>, id: u64, r: Seq<SpecStreamEvent>)
    requires
        conn_release_step(c0, c1, id),
        conn_peer_inv(c1),
        h3s_link(c0, es),
        h3s_batch_ok(es, r),
        rx_of(r, id).len() == 0,
    ensures
        h3s_batch_ok(h3s_es_next(c0, c1, es), r),
{
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            assert(release_step(s0, s1, id));
            assert forall|k: int| 0 <= k < r.len() implies #[trigger] h3s_held_one(s1, r[k]) by {
                assert(h3s_held_one(s0, r[k]));
                if let Some(x) = rx_event_id(r[k]) {
                    if x == id {
                        lemma_rx_of_nonempty(r, k, id);
                    }
                }
            }
            assert forall|x: u64| #[trigger] h3s_suf_one(s1, r, x) by {
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
                assert(h3s_suf_one(s0, r, x));
            }
        },
        (None, _) => {
            assert(es is Some ==> c0.streams.streams is None);
        },
        _ => {},
    }
}

/// `on_stream_data(id, data, fin)` keeps `h3s_fin_ok` and the batch's: h3 sees the FIN of `id` only from this event
/// (terminal, so drained), or saw it before (then the batch held no event of `id`, but its first one is).
pub proof fn lemma_fin_feed_data(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<Output>,
)
    requires
        h3s_es_inv(c, h0, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Data { id, data, fin }),
        !h0.v_closed(),
        h3_inv(h1),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3s_fin_ok(c, h0, es),
        h3s_batch_fin(h0, rest),
    ensures
        h3s_fin_ok(c, h1, es),
        h3s_batch_fin(h1, rest.skip(1)),
{
    if !h1.v_closed() {
        assert forall|x: u64| #[trigger] h1.v_req_known(x) && h1.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c, es, x) && rx_of(rest.skip(1), x).len() == 0 by {
            if x == id {
                lemma_fin_seen_data(h0, h1, id, data, fin, o1);
                lemma_batch_head(es, rest, id);
                lemma_drained_terminal(c, h0, es, rest, id);
            } else {
                lemma_frame_req(h0, h1, Some(id), x);
                lemma_rx_of_skip(rest, x);
            }
        }
    }
}

/// `on_stream_reset(id, code)` keeps `h3s_fin_ok` and the batch's (the reset is terminal).
pub proof fn lemma_fin_feed_reset(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    code: u64, unread: bool,
    o1: Seq<Output>,
)
    requires
        h3s_es_inv(c, h0, es),
        c.streams.events.len() == 0,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::Reset { id, code }),
        !h0.v_closed(),
        h3_inv(h1),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
        h3s_fin_ok(c, h0, es),
        h3s_batch_fin(h0, rest),
    ensures
        h3s_fin_ok(c, h1, es),
        h3s_batch_fin(h1, rest.skip(1)),
{
    if !h1.v_closed() {
        assert forall|x: u64| #[trigger] h1.v_req_known(x) && h1.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c, es, x) && rx_of(rest.skip(1), x).len() == 0 by {
            if x == id {
                lemma_drained_terminal(c, h0, es, rest, id);
            } else {
                lemma_frame_req(h0, h1, Some(id), x);
                lemma_rx_of_skip(rest, x);
            }
        }
    }
}

/// `on_stop_sending(id, code)` keeps `h3s_fin_ok` and the batch's (it changes no FIN), writes nothing on a request
/// stream, and a stream it drops had its FIN seen: drained, and the rest of the batch holds none of its events.
pub proof fn lemma_fin_feed_stop(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    code: u64,
    o1: Seq<Output>,
)
    requires
        rest.len() > 0,
        rest[0] == (SpecStreamEvent::StopSending { id, code }),
        !h0.v_closed(),
        h3_inv(h1),
        h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
        h3_kept(h0, h1, id, false),
        h3s_fin_ok(c, h0, es),
        h3s_batch_fin(h0, rest),
    ensures
        h3s_fin_ok(c, h1, es),
        h3s_batch_fin(h1, rest.skip(1)),
        id != 3 ==> o1.len() == 0,
        h0.v_req_known(id) && !h1.v_req_known(id) && !h1.v_closed() ==> h3s_drained(c, es, id) && rx_of(
            rest.skip(1),
            id,
        ).len() == 0,
{
    assert(o1.skip(0) =~= o1);
    assert(h3::conn::added(Seq::<Output>::empty(), o1) =~= outs_view(o1));
    lemma_rx_of_skip(rest, id);
    if !h1.v_closed() {
        assert forall|x: u64| #[trigger] h1.v_req_known(x) && h1.v_req_state(x)->0.fin_seen implies x % 4 == 0
            && h3s_drained(c, es, x) && rx_of(rest.skip(1), x).len() == 0 by {
            lemma_rx_of_skip(rest, x);
            if x != id {
                lemma_frame_req(h0, h1, Some(id), x);
            }
        }
    }
}

/// A skipped call: h3 unchanged, the batch's invariant moves on.
pub proof fn lemma_fin_skip(h: SpecH3, rest: Seq<SpecStreamEvent>)
    requires
        rest.len() > 0,
        h3s_batch_fin(h, rest),
    ensures
        h3s_batch_fin(h, rest.skip(1)),
{
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] h.v_req_known(x) && h.v_req_state(x)->0.fin_seen implies rx_of(rest.skip(1), x).len()
            == 0 by {
            lemma_rx_of_skip(rest, x);
        }
    }
}


/// While the transport holds streams, its receiving part of stream `id` was handed back (ruling H34F-R18: the leak
/// this rules out is a live, unreleased stream h3 no longer tracks).
pub open spec fn h3s_freed(c: SpecConn, es: Option<Streams>, id: u64) -> bool {
    c.streams.streams is Some ==> es is Some && es->0.is_released(id)
}

/// A release of request stream `id`, whose receiving part ended, frees it.
pub proof fn lemma_release_frees(c0: SpecConn, c1: SpecConn, es: Option<Streams>, id: u64)
    requires
        conn_release_step(c0, c1, id),
        h3s_link(c0, es),
        id % 4 == 0,
        c0.streams.streams is Some ==> es->0.rx_ended(id),
    ensures
        h3s_freed(c1, h3s_es_next(c0, c1, es), id),
{
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            s0.lemma_rx_history();
            s0.lemma_removed_released();
            assert(release_step(s0, s1, id));
            assert(s1.is_released(id));
        },
        _ => {},
    }
}

} // verus!

