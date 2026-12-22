//! Master clause A, sent bytes, in the glue: on every request stream, the bytes the glue wrote to the transport are a
//! prefix of what h3 emitted there (`emitted`), what is queued is the rest, and a FIN is written only after all of it,
//! on a response h3 has ended. The transport sends only what was written, at its offset (`stream_from`,
//! streams/mod.rs), so what the peer reassembles is h3's output.
//!
//! `h3s_tx_all` is the invariant (a `wf_at` conjunct, beside `h3s_rel_all`: `bt` is the batch being fed, `ex` the
//! stream whose event or release the current step still owes). The lemmas carry it over each kind of step.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_step::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecPending;
use crate::recv_stream::SpecStreamEvent;
use crate::streams::Streams;
use h3::api_spec::h3_view::SpecH3;
use crate::frame::SpecFrame;
use wire::varint::VARINT_MAX;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api::conn::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_rr::pq_has;
#[cfg(verus_keep_ghost)]
use crate::conn::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_pend::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_queue::*;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{event_views, ends_stream, recv_events_ok};
#[cfg(verus_keep_ghost)]
use crate::streams::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_spoken::*;

verus! {

/// What h3 emitted on each stream, in order.
pub type Emitted = spec_fn(u64) -> Seq<u8>;

/// Something of request stream `x`'s response exists: h3 emitted a byte of it, it is queued, or its FIN was written.
pub open spec fn tx_spoke(c: SpecConn, p: Seq<SpecPending>, em: Emitted, x: u64) -> bool {
    ||| em(x).len() > 0
    ||| pq_has(p, x)
    ||| c.streams.streams matches Some(s) && s.fin_sent(x)
}

/// h3 starts no response on `x` again: it is closed, the glue released `x`, h3 tracks it as answered, or it let go of it
/// and no event of `x` is left to feed.
pub open spec fn tx_settled(c: SpecConn, h: SpecH3, s: Streams, bt: Seq<SpecStreamEvent>, ex: Option<u64>, x: u64) -> bool {
    ||| h.v_closed()
    ||| s.is_released(x)
    ||| h.v_req_known(x) && h3_spoken(h, x)
    ||| !h.v_req_known(x) && (ex == Some(x) || (s.rx_ended(x) && rx_of(event_views(c.streams.events), x).len() == 0
        && rx_of(bt, x).len() == 0))
}

/// Entry `e` holds the rest of what h3 emitted on its stream (`m`), unless the stream was reset; its FIN ends it.
pub open spec fn tx_entry(s: Streams, h: SpecH3, m: Seq<u8>, e: SpecPending) -> bool {
    &&& e.off <= e.data.len()
    &&& e.fin ==> h.v_closed() || h3_over(h, e.id)
    &&& s.send_reset(e.id) || m == s.wrote(e.id) + e.data.skip(e.off as int)
}

/// Request stream `x`: what was written, what is queued and what h3 emitted (`m`). Stated while `m` fits a stream
/// (RFC 9000 §4.5: offsets are below 2^62), past which the transport refuses a write.
pub open spec fn tx_match(s: Streams, h: SpecH3, p: Seq<SpecPending>, m: Seq<u8>, x: u64) -> bool {
    m.len() <= VARINT_MAX ==> {
        &&& s.wrote(x).is_prefix_of(m)
        &&& forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x ==> tx_entry(s, h, m, p[i])
        &&& !pq_has(p, x) ==> s.send_reset(x) || s.wrote(x) == m
        &&& s.fin_sent(x) ==> !pq_has(p, x) && s.wrote(x) == m && (h.v_closed() || h3_over(h, x))
    }
}

/// The invariant of request stream `x`.
pub open spec fn tx_one(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    em: Emitted,
    bt: Seq<SpecStreamEvent>,
    ex: Option<u64>,
    x: u64,
) -> bool {
    x % 4 == 0 ==> {
        // A stream h3 tracks or answered has a receive history (so the transport holds its sending part).
        &&& tx_spoke(c, p, em, x) || (h.v_req_known(x) && !h.v_closed()) ==> es is Some && es->0.rx_spec(x).events.len() > 0
        &&& tx_spoke(c, p, em, x) ==> tx_settled(c, h, es->0, bt, ex, x)
        &&& c.streams.streams matches Some(s) ==> tx_match(s, h, p, em(x), x)
    }
}

#[verifier::opaque]
pub open spec fn h3s_tx_all(
    c: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    em: Emitted,
    bt: Seq<SpecStreamEvent>,
    ex: Option<u64>,
) -> bool {
    forall|x: u64| #[trigger] tx_one(c, h, es, p, em, bt, ex, x)
}

// =============================================================================
// Connection steps
// =============================================================================

/// A connection op that writes nothing: the written bytes and FINs kept, a reset stays (streams it creates have none).
#[verifier::opaque]
pub open spec fn conn_tx_kept(c0: SpecConn, c1: SpecConn) -> bool {
    c1.streams.streams matches Some(s1) ==> match c0.streams.streams {
        Some(s0) => {
            &&& s1.tx_hist() == s0.tx_hist()
            &&& forall|x: u64| #[trigger] s0.send_reset(x) ==> s1.send_reset(x)
        },
        None => forall|x: u64| (#[trigger] s1.wrote(x)).len() == 0 && !s1.fin_sent(x),
    }
}

/// Every op given frames `src` that writes nothing and no FIN.
pub proof fn lemma_tx_kept_of(c0: SpecConn, c1: SpecConn, src: ISet<SpecFrame>, rst: Option<u64>)
    requires
        conn_hist_step(c0, c1, src, None),
        conn_peer_step(c0, c1) || conn_peer_step_by(c0, c1, None, rst),
    ensures
        conn_tx_kept(c0, c1),
{
    reveal(conn_tx_kept);
    reveal(hist_step);
    reveal(peer_step);
    reveal(peer_step_by);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    match (c0.streams.streams, c1.streams.streams) {
        (None, Some(s1)) => {
            let s = if conn_peer_step(c0, c1) {
                choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n)
            } else {
                choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step_by(s, s1, n, None, rst)
            };
            assert forall|x: u64| (#[trigger] s1.wrote(x)).len() == 0 && !s1.fin_sent(x) by {
                assert(s1.rx_spec(x).ins.len() == 0);
                assert(!s.send_ended(x));
                if s1.fin_sent(x) {
                    assert(s.fin_sent(x));
                }
            }
            assert(conn_tx_kept(c0, c1));
        },
        (Some(s0), Some(s1)) => {
            assert(hist_step(s0, s1, src, None));
            assert(s1.tx_hist() == s0.tx_hist());
            assert forall|x: u64| #[trigger] s0.send_reset(x) implies s1.send_reset(x) by {}
            assert(conn_tx_kept(c0, c1));
        },
        _ => {},
    }
}

/// What a connection op does to the streams' receive side, as the invariant reads it.
proof fn lemma_tx_rx(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, ex: Option<u64>, x: u64)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        es is Some,
    ensures
        h3s_es_next(c0, c1, es) is Some,
        es->0.rx_spec(x).events.len() > 0 ==> h3s_es_next(c0, c1, es)->0.rx_spec(x).events.len() > 0,
        tx_settled(c0, h, es->0, bt, ex, x) ==> tx_settled(c1, h, h3s_es_next(c0, c1, es)->0, bt, ex, x),
{
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v1 == v0 + n);
    lemma_rx_of_add(v0, n, x);
    let s0 = es->0;
    if c0.streams.streams is Some {
        if c1.streams.streams is None {
            assert(exists|s1: Streams| s1.wf() && #[trigger] peer_rx(s0, s1, n));
        }
        let s1 = h3s_es_next(c0, c1, es)->0;
        assert(s1.wf() && peer_rx(s0, s1, n));
        assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
        assert(s1.is_released(x) == s0.is_released(x));
        if s0.rx_ended(x) {
            lemma_terminal_final(s0, s1, n, x);
            assert(rx_of(n, x) =~= Seq::<SpecStreamEvent>::empty());
            assert(s1.rx_spec(x).events =~= s0.rx_spec(x).events);
            lemma_ended_same(s0, s1, x);
        }
    } else {
        assert(c1.streams.streams is None) by {
            lemma_es_step(c0, c1, h, es);
        }
        assert(n.len() == 0);
        assert(v1 =~= v0);
    }
}

/// A connection op that writes nothing keeps the invariant.
pub proof fn lemma_tx_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        conn_tx_kept(c0, c1),
    ensures
        forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_tx_all(c0, h, es, p, em, bt, ex) ==> #[trigger] h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p, em, bt, ex),
{
    let es1 = h3s_es_next(c0, c1, es);
    assert forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
        h3s_tx_all(c0, h, es, p, em, bt, ex) implies #[trigger] h3s_tx_all(c1, h, es1, p, em, bt, ex) by {
        reveal(h3s_tx_all);
        reveal(conn_tx_kept);
        assert forall|x: u64| #[trigger] tx_one(c1, h, es1, p, em, bt, ex, x) by {
            assert(tx_one(c0, h, es, p, em, bt, ex, x));
            if es is Some {
                lemma_tx_rx(c0, c1, h, es, bt, ex, x);
            }
            match (c0.streams.streams, c1.streams.streams) {
                (Some(s0), Some(s1)) => {
                    lemma_same_writes(s0, s1, x);
                    if x % 4 == 0 {
                        lemma_tx_match_kept(s0, s1, h, p, em(x), x);
                    }
                },
                (None, Some(s1)) => {
                    assert(es is None);
                    assert(s1.wrote(x).len() == 0);
                    if x % 4 == 0 {
                        assert(!tx_spoke(c0, p, em, x));
                        assert(s1.wrote(x) =~= em(x));
                    }
                },
                _ => {},
            }
        }
    }
}

/// `tx_match` reads only the written bytes, the FIN and the reset.
proof fn lemma_tx_match_kept(s0: Streams, s1: Streams, h: SpecH3, p: Seq<SpecPending>, m: Seq<u8>, x: u64)
    requires
        s1.wrote(x) == s0.wrote(x),
        s1.fin_sent(x) == s0.fin_sent(x),
        s0.send_reset(x) ==> s1.send_reset(x),
        tx_match(s0, h, p, m, x),
    ensures
        tx_match(s1, h, p, m, x),
{
    if m.len() <= VARINT_MAX {
        assert forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x implies tx_entry(s1, h, m, p[i]) by {
            assert(tx_entry(s0, h, m, p[i]));
        }
    }
}

/// An op that leaves the streams alone.
pub proof fn lemma_tx_same(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        c1.streams == c0.streams,
    ensures
        forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_tx_all(c0, h, es, p, em, bt, ex) ==> #[trigger] h3s_tx_all(c1, h, es, p, em, bt, ex),
{
    assert forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
        h3s_tx_all(c0, h, es, p, em, bt, ex) implies #[trigger] h3s_tx_all(c1, h, es, p, em, bt, ex) by {
        reveal(h3s_tx_all);
        assert forall|x: u64| #[trigger] tx_one(c1, h, es, p, em, bt, ex, x) by {
            assert(tx_one(c0, h, es, p, em, bt, ex, x));
        }
    }
}

/// N8: the held events dropped (`lemma_g_clear`).
pub proof fn lemma_tx_clear(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>)
    requires
        c1.streams.streams == c0.streams.streams,
        c1.streams.events.len() == 0,
    ensures
        forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_tx_all(c0, h, es, p, em, bt, ex) ==> #[trigger] h3s_tx_all(c1, h, es, p, em, bt, ex),
{
    assert(event_views(c1.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    assert forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
        h3s_tx_all(c0, h, es, p, em, bt, ex) implies #[trigger] h3s_tx_all(c1, h, es, p, em, bt, ex) by {
        reveal(h3s_tx_all);
        assert forall|x: u64| #[trigger] tx_one(c1, h, es, p, em, bt, ex, x) by {
            assert(tx_one(c0, h, es, p, em, bt, ex, x));
            assert(rx_of(event_views(c1.streams.events), x) =~= Seq::<SpecStreamEvent>::empty());
        }
    }
}

/// `poll_stream_events`: the events held become the batch.
pub proof fn lemma_tx_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted)
    requires
        h3s_link(c0, es),
        conn_poll_step(c0, c1),
        c1.streams.events.len() == 0,
        h3s_tx_all(c0, h, es, p, em, Seq::empty(), None),
    ensures
        h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p, em, event_views(c0.streams.events), None),
{
    reveal(h3s_tx_all);
    let es1 = h3s_es_next(c0, c1, es);
    let v0 = event_views(c0.streams.events);
    assert(event_views(c1.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    assert forall|x: u64| #[trigger] tx_one(c1, h, es1, p, em, v0, None, x) by {
        assert(tx_one(c0, h, es, p, em, Seq::empty(), None, x));
        lemma_poll_same(c0, c1, es, x);
        assert(rx_of(event_views(c1.streams.events), x) =~= Seq::<SpecStreamEvent>::empty());
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            lemma_quiet_writes(s0, s1);
            lemma_same_writes(s0, s1, x);
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            if x % 4 == 0 {
                        lemma_tx_match_kept(s0, s1, h, p, em(x), x);
                    }
        }
    }
}

/// `stream_release`: nothing written, no history changed; a released stream stays settled.
pub proof fn lemma_tx_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, id: u64)
    requires
        h3s_link(c0, es),
        conn_peer_inv(c1),
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
    ensures
        forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
            h3s_tx_all(c0, h, es, p, em, bt, ex) ==> #[trigger] h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p, em, bt, ex),
{
    let es1 = h3s_es_next(c0, c1, es);
    assert forall|em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>|
        h3s_tx_all(c0, h, es, p, em, bt, ex) implies #[trigger] h3s_tx_all(c1, h, es1, p, em, bt, ex) by {
        reveal(h3s_tx_all);
        assert forall|x: u64| #[trigger] tx_one(c1, h, es1, p, em, bt, ex, x) by {
            assert(tx_one(c0, h, es, p, em, bt, ex, x));
            if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
                lemma_quiet_writes(s0, s1);
                lemma_same_writes(s0, s1, x);
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
                lemma_ended_same(s0, s1, x);
                assert(s0.is_released(x) ==> s1.is_released(x));
                if x % 4 == 0 {
                        lemma_tx_match_kept(s0, s1, h, p, em(x), x);
                    }
            }
        }
    }
}

// =============================================================================
// The batch and the exemption
// =============================================================================

/// An exemption only weakens it.
pub proof fn lemma_tx_ex(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_tx_all(c, h, es, p, em, bt, None),
    ensures
        h3s_tx_all(c, h, es, p, em, bt, Some(id)),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, p, em, bt, Some(id), x) by {
        assert(tx_one(c, h, es, p, em, bt, None, x));
    }
}

/// The exempt stream is tracked, released, or has no event left: no exemption.
pub proof fn lemma_tx_unex(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_tx_all(c, h, es, p, em, bt, Some(id)),
        id % 4 == 0 && !h.v_closed() && !h.v_req_known(id) && es is Some ==> es->0.is_released(id) || (h3s_drained(c, es, id)
            && rx_of(bt, id).len() == 0),
    ensures
        h3s_tx_all(c, h, es, p, em, bt, None),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, p, em, bt, None, x) by {
        assert(tx_one(c, h, es, p, em, bt, Some(id), x));
    }
}

/// The batch minus its first event.
pub proof fn lemma_tx_skip(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, rk: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        rk.len() > 0,
        h3s_tx_all(c, h, es, p, em, rk, ex),
    ensures
        h3s_tx_all(c, h, es, p, em, rk.skip(1), ex),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, p, em, rk.skip(1), ex, x) by {
        assert(tx_one(c, h, es, p, em, rk, ex, x));
        lemma_rx_of_skip(rk, x);
    }
}

// =============================================================================
// h3 steps
// =============================================================================

/// h3 takes an event of the batch for stream `id` (or a send call, or a STOP_SENDING, on a stream it tracks): it lets go
/// of no other stream, and starts tracking no other.
pub proof fn lemma_tx_h3(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_tx_all(c, h0, es, p, em, bt, None),
        !h0.v_closed(),
        h3s_g1(h0, es),
        h3_spoken_kept(h0, h1),
        forall|y: u64| y != id ==> #[trigger] h1.v_req_known(y) == h0.v_req_known(y),
        // Newly tracked only by an event of the batch, on an unreleased stream.
        h1.v_req_known(id) && !h0.v_req_known(id) ==> es is Some && !es->0.is_released(id) && rx_of(bt, id).len() > 0
            && es->0.rx_spec(id).events.len() > 0,
    ensures
        h3s_tx_all(c, h1, es, p, em, bt, Some(id)),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h1, es, p, em, bt, Some(id), x) by {
        assert(tx_one(c, h0, es, p, em, bt, None, x));
        assert(x != id ==> h1.v_req_known(x) == h0.v_req_known(x));
        assert(h0.v_req_known(x) && h3_spoken(h0, x) && !h1.v_closed() ==> h3_spoken(h1, x));
        assert(h0.v_req_known(x) && h3_over(h0, x) && !h1.v_closed() ==> h3_over(h1, x));
        if h0.v_req_known(x) {
            assert(h3s_tracks(h0, x));
            assert(!es->0.is_released(x));
        }
        if x % 4 == 0 {
            if let Some(s) = c.streams.streams {
                let m = em(x);
                if m.len() <= VARINT_MAX && tx_spoke(c, p, em, x) {
                    assert forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x implies tx_entry(s, h1, m, p[i]) by {
                        assert(tx_entry(s, h0, m, p[i]));
                    }
                }
            }
        }
    }
}

/// The invariant reads the emitted bytes of request streams only.
pub proof fn lemma_tx_em(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em0: Emitted, em1: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_tx_all(c, h, es, p, em0, bt, ex),
        forall|x: u64| x % 4 == 0 ==> #[trigger] em1(x) == em0(x),
    ensures
        h3s_tx_all(c, h, es, p, em1, bt, ex),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, p, em1, bt, ex, x) by {
        assert(tx_one(c, h, es, p, em0, bt, ex, x));
        assert(x % 4 == 0 ==> em1(x) == em0(x));
    }
}

/// A request stream h3 may still answer, or was not spoken on, has nothing emitted, queued or ended.
pub proof fn lemma_tx_unspoken(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_tx_all(c, h, es, p, em, bt, None),
        h3s_g1(h, es),
        !h.v_closed(),
        id % 4 == 0,
        es is Some && !es->0.is_released(id),
        !(h.v_req_known(id) && h3_spoken(h, id)),
        h.v_req_known(id) || rx_of(bt, id).len() > 0,
    ensures
        !tx_spoke(c, p, em, id),
{
    reveal(h3s_tx_all);
    assert(tx_one(c, h, es, p, em, bt, None, id));
}

// =============================================================================
// The queue
// =============================================================================

/// Queues that hold the same entries on request streams.
pub open spec fn pq_req_same(p0: Seq<SpecPending>, p1: Seq<SpecPending>) -> bool {
    &&& forall|x: u64| x % 4 == 0 ==> #[trigger] pq_has(p1, x) == pq_has(p0, x)
    &&& forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id % 4 == 0 ==> p0.contains(p1[i])
}

/// The queue changed only in entries of our control stream.
pub proof fn lemma_tx_queue(c: SpecConn, h: SpecH3, es: Option<Streams>, p0: Seq<SpecPending>, p1: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_tx_all(c, h, es, p0, em, bt, ex),
        pq_req_same(p0, p1),
    ensures
        h3s_tx_all(c, h, es, p1, em, bt, ex),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, p1, em, bt, ex, x) by {
        assert(tx_one(c, h, es, p0, em, bt, ex, x));
        if x % 4 == 0 {
            assert(pq_has(p1, x) == pq_has(p0, x));
            if let Some(s) = c.streams.streams {
                if em(x).len() <= VARINT_MAX {
                    assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies tx_entry(s, h, em(x), p1[i]) by {
                        let j = choose|j: int| 0 <= j < p0.len() && p0[j] == p1[i];
                        assert(tx_entry(s, h, em(x), p0[j]));
                    }
                }
            }
        }
    }
}

/// `em` with `d` emitted on `id`.
pub open spec fn em_add(em: Emitted, id: u64, d: Seq<u8>) -> Emitted {
    |x: u64| if x == id { em(x) + d } else { em(x) }
}

/// h3's write on request stream `e.id` joins the queue: the stream had no entry and no FIN, and h3 now counts it as
/// answered (ended, if the write has FIN).
pub proof fn lemma_tx_push(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, e: SpecPending, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_tx_all(c, h, es, p, em, bt, ex),
        e.id % 4 == 0,
        e.off == 0,
        !pq_has(p, e.id),
        c.streams.streams matches Some(s) ==> !s.fin_sent(e.id),
        es is Some && es->0.rx_spec(e.id).events.len() > 0,
        tx_settled(c, h, es->0, bt, ex, e.id),
        e.fin ==> h.v_closed() || h3_over(h, e.id),
    ensures
        h3s_tx_all(c, h, es, p.push(e), em_add(em, e.id, e.data), bt, ex),
{
    reveal(h3s_tx_all);
    let q = p.push(e);
    let em1 = em_add(em, e.id, e.data);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, q, em1, bt, ex, x) by {
        assert(tx_one(c, h, es, p, em, bt, ex, x));
        if x != e.id {
            assert(pq_has(q, x) == pq_has(p, x)) by {
                if pq_has(p, x) {
                    let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x;
                    assert(q[i].id == x);
                }
                if pq_has(q, x) {
                    let i = choose|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == x;
                    assert(i < p.len());
                    assert(p[i].id == x);
                }
            }
        } else {
            assert(q[p.len() as int].id == x);
            assert(e.data.skip(0) =~= e.data);
        }
        if x % 4 == 0 {
            if let Some(s) = c.streams.streams {
                let m1 = em1(x);
                if m1.len() <= VARINT_MAX {
                    assert(em(x).len() <= m1.len());
                    assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == x implies tx_entry(s, h, m1, q[i]) by {
                        if i < p.len() {
                            assert(p[i].id == x);
                            assert(tx_entry(s, h, em(x), p[i]));
                        }
                    }
                }
            }
        }
    }
}

/// Our reset of request stream `id` after its queued writes were dropped (`reset_with`).
pub proof fn lemma_tx_reset(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p0: Seq<SpecPending>,
    p1: Seq<SpecPending>,
    em: Emitted,
    bt: Seq<SpecStreamEvent>,
    ex: Option<u64>,
    id: u64,
    code: u64,
)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c0),
        conn_peer_inv(c1),
        conn_step_stream_reset(c0, c1, id, code),
        h3s_tx_all(c0, h, es, p0, em, bt, ex),
        h3s_pend_ok(c0, h, es, p0),
        !pq_has(p1, id),
        forall|x: u64| x != id ==> #[trigger] pq_has(p1, x) == pq_has(p0, x),
        forall|i: int| 0 <= i < p1.len() ==> p0.contains(#[trigger] p1[i]),
    ensures
        h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p1, em, bt, ex),
{
    lemma_rx_step_of_by(c0, c1, None, Some(id));
    lemma_tx_kept_of(c0, c1, ISet::empty(), Some(id));
    lemma_tx_step(c0, c1, h, es, p0);
    let es1 = h3s_es_next(c0, c1, es);
    assert(h3s_tx_all(c1, h, es1, p0, em, bt, ex));
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c1, h, es1, p1, em, bt, ex, x) by {
        assert(tx_one(c1, h, es1, p0, em, bt, ex, x));
        if x != id {
            assert(pq_has(p1, x) == pq_has(p0, x));
        }
        if x % 4 == 0 {
            if let Some(s1) = c1.streams.streams {
                if em(x).len() <= VARINT_MAX {
                    assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies tx_entry(s1, h, em(x), p1[i]) by {
                        let j = choose|j: int| 0 <= j < p0.len() && p0[j] == p1[i];
                        assert(tx_entry(s1, h, em(x), p0[j]));
                    }
                    if x == id && pq_has(p0, id) && c0.streams.streams is Some {
                        let s0 = c0.streams.streams->0;
                        let k = choose|k: int| 0 <= k < p0.len() && (#[trigger] p0[k]).id == id;
                        assert(h3s_entry_ok(c0, h, es, p0[k].id, p0[k].data.len()));
                        assert(tx_one(c0, h, es, p0, em, bt, ex, id));
                        s0.lemma_removed_released();
                        lemma_reset_recorded(s0, s1, id);
                        reveal(conn_tx_kept);
                    }
                }
            }
        }
    }
}

// =============================================================================
// The flush
// =============================================================================

/// One try of the front entry (`flush_front`): `given` bytes from its offset written, `r` the transport's answer; the
/// entry then popped (written whole, or refused) or moved to the back past what was taken.
pub proof fn lemma_tx_flush(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p0: Seq<SpecPending>,
    p1: Seq<SpecPending>,
    em: Emitted,
    given: nat,
    fin: bool,
    r: Result<usize, ()>,
)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c0),
        conn_peer_inv(c1),
        h3s_tx_all(c0, h, es, p0, em, Seq::empty(), None),
        h3s_pend_ok(c0, h, es, p0),
        pq_ids_distinct(p0),
        p0.len() > 0,
        p0[0].off + given <= p0[0].data.len(),
        ({
            let e = p0[0];
            let d = e.data.subrange(e.off as int, (e.off + given) as int);
            &&& fin == (e.fin && given == e.data.len() - e.off)
            &&& conn_step_stream_write(c0, c1, e.id, d, fin, r)
            &&& r is Err ==> allowed_stream_write_err(
                c0.streams.streams is Some,
                stream_writable(c0, e.id, stream_write_len(c0, e.id, given)),
            )
            &&& match r {
                Ok(w) => if given == e.data.len() - e.off && w == given {
                    p1 == p0.skip(1)
                } else {
                    p1 == pq_rotated(p0, e.off + w as nat)
                },
                Err(_) => p1 == p0.skip(1),
            }
        }),
    ensures
        h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p1, em, Seq::empty(), if p0[0].id % 4 == 0 && p1 == p0.skip(1) { Some(p0[0].id) } else { None }),
{
    let e = p0[0];
    let id = e.id;
    let d = e.data.subrange(e.off as int, (e.off + given) as int);
    let es1 = h3s_es_next(c0, c1, es);
    let bt = Seq::<SpecStreamEvent>::empty();
    let ex = if id % 4 == 0 && p1 == p0.skip(1) { Some(id) } else { None::<u64> };
    lemma_rx_step_of_by(c0, c1, write_fin(id, given, fin, r), None);
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c1, h, es1, p1, em, bt, ex, x) by {
        assert(tx_one(c0, h, es, p0, em, bt, None, x));
        if x % 4 == 0 {
            if x != id {
                lemma_front_other(p0, p1, x);
            } else {
                assert(pq_has(p0, id));
            }
            if es is Some {
                lemma_tx_rx(c0, c1, h, es, bt, None, x);
            }
            lemma_tx_flush_one(c0, c1, h, es, p0, p1, em, given, fin, r, x);
        }
    }
}

/// Entries of other streams than the front's are kept by a pop or a rotate.
proof fn lemma_front_other(p0: Seq<SpecPending>, p1: Seq<SpecPending>, x: u64)
    requires
        p0.len() > 0,
        p0[0].id != x,
        p1 == p0.skip(1) || exists|off: nat| p1 == #[trigger] pq_rotated(p0, off),
    ensures
        pq_has(p1, x) == pq_has(p0, x),
        forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x ==> i + 1 < p0.len() && p1[i] == p0[i + 1],
{
    if pq_has(p0, x) {
        let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).id == x;
        assert(p1[i - 1] == p0[i]);
    }
    if pq_has(p1, x) {
        let i = choose|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x;
        assert(p1[i] == p0[i + 1]);
    }
}

/// `lemma_tx_flush` of request stream `x`: what the streams and the queue hold of it, and its FIN.
proof fn lemma_tx_flush_one(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p0: Seq<SpecPending>,
    p1: Seq<SpecPending>,
    em: Emitted,
    given: nat,
    fin: bool,
    r: Result<usize, ()>,
    x: u64,
)
    requires
        x % 4 == 0,
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c0),
        conn_peer_inv(c1),
        tx_one(c0, h, es, p0, em, Seq::empty(), None, x),
        h3s_pend_ok(c0, h, es, p0),
        pq_ids_distinct(p0),
        p0.len() > 0,
        p0[0].off + given <= p0[0].data.len(),
        x != p0[0].id ==> pq_has(p1, x) == pq_has(p0, x),
        x != p0[0].id ==> forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x ==> i + 1 < p0.len() && p1[i] == p0[i + 1],
        ({
            let e = p0[0];
            let d = e.data.subrange(e.off as int, (e.off + given) as int);
            &&& fin == (e.fin && given == e.data.len() - e.off)
            &&& conn_step_stream_write(c0, c1, e.id, d, fin, r)
            &&& r is Err ==> allowed_stream_write_err(
                c0.streams.streams is Some,
                stream_writable(c0, e.id, stream_write_len(c0, e.id, given)),
            )
            &&& match r {
                Ok(w) => if given == e.data.len() - e.off && w == given {
                    p1 == p0.skip(1)
                } else {
                    p1 == pq_rotated(p0, e.off + w as nat)
                },
                Err(_) => p1 == p0.skip(1),
            }
        }),
    ensures
        tx_spoke(c1, p1, em, x) ==> tx_spoke(c0, p0, em, x),
        c1.streams.streams matches Some(s1) ==> tx_match(s1, h, p1, em(x), x),
{
    let e = p0[0];
    let id = e.id;
    let d = e.data.subrange(e.off as int, (e.off + given) as int);
    let f = write_fin(id, given, fin, r);
    let w = write_of(id, d, r);
    if x == id {
        assert(pq_has(p0, id));
    }
    reveal(peer_step_by);
    reveal(hist_step);
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            assert(s1.fin_sent(x) ==> s0.fin_sent(x) || f == Some(x));
            assert(s0.send_reset(x) ==> s1.send_reset(x));
            assert(s0.fin_sent(x) ==> s1.fin_sent(x));
            assert(s1.wrote(x) == s0.wrote(x) + write_on(w, x));
            let m = em(x);
            if m.len() <= VARINT_MAX {
                if x != id {
                    assert(s1.wrote(x) =~= s0.wrote(x));
                    assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies tx_entry(s1, h, m, p1[i]) by {
                        assert(tx_entry(s0, h, m, p0[i + 1]));
                    }
                } else {
                    assert(tx_entry(s0, h, m, p0[0]));
                    assert(!s0.fin_sent(id));
                    lemma_flush_self(c0, c1, h, es, p0, p1, em, given, fin, r, s0, s1);
                }
            }
        },
        (None, Some(s1)) => {
            let n = ev_pushed(c0.streams.events, c1.streams.events);
            let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step_by(s, s1, n, f, None);
            assert(es is None);
            assert(!s.send_ended(x));
            assert(s1.rx_spec(x).ins.len() == 0);
            assert(s1.wrote(x) =~= em(x));
        },
        _ => {},
    }
}

/// The front entry's own stream.
proof fn lemma_flush_self(
    c0: SpecConn,
    c1: SpecConn,
    h: SpecH3,
    es: Option<Streams>,
    p0: Seq<SpecPending>,
    p1: Seq<SpecPending>,
    em: Emitted,
    given: nat,
    fin: bool,
    r: Result<usize, ()>,
    s0: Streams,
    s1: Streams,
)
    requires
        p0.len() > 0,
        p0[0].id % 4 == 0,
        c0.streams.streams == Some(s0),
        es == Some(s0),
        s0.wf(),
        h3s_pend_ok(c0, h, es, p0),
        pq_ids_distinct(p0),
        p0[0].off + given <= p0[0].data.len(),
        s0.rx_spec(p0[0].id).events.len() > 0,
        em(p0[0].id).len() <= VARINT_MAX,
        tx_match(s0, h, p0, em(p0[0].id), p0[0].id),
        !s0.fin_sent(p0[0].id),
        s0.send_reset(p0[0].id) ==> s1.send_reset(p0[0].id),
        s1.fin_sent(p0[0].id) ==> write_fin(p0[0].id, given, fin, r) == Some(p0[0].id),
        fin == (p0[0].fin && given == p0[0].data.len() - p0[0].off),
        r matches Ok(n) ==> n <= given,
        s1.wrote(p0[0].id) == s0.wrote(p0[0].id) + write_on(
            write_of(p0[0].id, p0[0].data.subrange(p0[0].off as int, (p0[0].off + given) as int), r),
            p0[0].id,
        ),
        write_open(Some(s0), p0[0].id, given, fin, r),
        r is Err ==> !stream_writable(c0, p0[0].id, stream_write_len(c0, p0[0].id, given)),
        match r {
            Ok(w) => if given == p0[0].data.len() - p0[0].off && w == given {
                p1 == p0.skip(1)
            } else {
                p1 == pq_rotated(p0, p0[0].off + w as nat)
            },
            Err(_) => p1 == p0.skip(1),
        },
    ensures
        tx_match(s1, h, p1, em(p0[0].id), p0[0].id),
{
    let e = p0[0];
    let id = e.id;
    let m = em(id);
    let d = e.data.subrange(e.off as int, (e.off + given) as int);
    let rest = e.data.skip(e.off as int);
    assert(tx_entry(s0, h, m, p0[0]));
    assert(!pq_has(p0.skip(1), id)) by {
        if pq_has(p0.skip(1), id) {
            let i = choose|i: int| 0 <= i < p0.skip(1).len() && (#[trigger] p0.skip(1)[i]).id == id;
            assert(pq_same(p0, 0, i + 1));
        }
    }
    match r {
        Err(_) => {
            assert(s1.wrote(id) =~= s0.wrote(id));
            assert(h3s_entry_ok(c0, h, es, p0[0].id, p0[0].data.len()));
            s0.lemma_removed_released();
            let n = stream_write_len(c0, id, given);
            assert(n <= given);
            lemma_refused_ended(s0, id, n);
            if !s0.send_reset(id) {
                assert(m.len() == s0.wrote(id).len() + rest.len());
            }
        },
        Ok(n) => {
            assert(s1.wrote(id) == s0.wrote(id) + d.take(n as int));
            if s0.send_reset(id) {
                assert(n == 0);
                assert(s1.wrote(id) =~= s0.wrote(id));
            } else {
                assert(m =~= s1.wrote(id) + e.data.skip(e.off + n));
            }
            if p1 == p0.skip(1) && given == e.data.len() - e.off && n == given {
                if !s0.send_reset(id) {
                    assert(e.data.skip(e.off + n).len() == 0);
                    assert(m =~= s1.wrote(id));
                }
            } else {
                let q = SpecPending { off: e.off + n as nat, ..e };
                assert(p1.last() == q);
                assert(p1[p1.len() - 1].id == id);
                assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == id implies tx_entry(s1, h, m, p1[i]) by {
                    if i < p1.len() - 1 {
                        assert(p0.skip(1)[i].id == id);
                    }
                }
            }
        },
    }
}

} // verus!
