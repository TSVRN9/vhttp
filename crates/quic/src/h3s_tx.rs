//! Master clause A, sent bytes, in the glue: on every stream, the bytes the glue wrote to the transport are a
//! prefix of what h3 emitted there (`emitted`), what is queued is the rest, and a FIN is written only after all of it,
//! on a response h3 has ended, and never on our control stream. The transport sends only what was written, at its offset (`stream_from`,
//! streams/mod.rs), so what the peer reassembles is h3's output.
//!
//! `h3s_tx_all` is the invariant (a `wf_at` conjunct, beside `h3s_rel_all`: `bt` is the batch being fed, `ex` the
//! stream whose event or release the current step still owes). The lemmas carry it over each kind of step.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_step::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_ensures::h3s_em_step;
#[cfg(verus_keep_ghost)]
use crate::h3_server_api::{h3s_bytes_ok, h3s_bytes_on};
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
use h3::api::{h3_quiet, h3_resets_only, h3_writes_new, h3_writes_only, h3_written};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_glue::h3_send_step;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_spoken::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::v_frame;
#[cfg(verus_keep_ghost)]
use h3::conn::writes_on;
use h3::conn::SpecOutput;

verus! {

/// What h3 emitted on each stream, in order.
pub type Said = spec_fn(u64) -> Seq<u8>;

/// ... and the request streams on which it wrote a piece of a response that did not end it (`parts`).
pub ghost struct Emitted {
    pub to: Said,
    pub parts: Set<u64>,
}

impl SpecH3Server {
    pub open spec fn em(self) -> Emitted {
        Emitted { to: self.emitted, parts: self.parts }
    }
}

impl Emitted {
    pub open spec fn at(self, x: u64) -> Seq<u8> {
        (self.to)(x)
    }
}

/// ... after its output `o`.
pub open spec fn em_put(em: Emitted, o: SpecOutput) -> Emitted {
    Emitted { to: em_out(em.to, o), parts: parts_put(em.parts, o) }
}

pub open spec fn parts_put(parts: Set<u64>, o: SpecOutput) -> Set<u64> {
    if o is StreamWrite && o->StreamWrite_stream_id % 4 == 0 && !o->StreamWrite_fin {
        parts.insert(o->StreamWrite_stream_id)
    } else {
        parts
    }
}

/// The end of the response on `x` is queued.
pub open spec fn fin_waits(p: Seq<SpecPending>, x: u64) -> bool {
    exists|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x && p[i].fin && p[i].off <= p[i].data.len()
}

/// A response `m` on `x`, not given in parts, has its end written or queued, unless the stream was reset.
pub open spec fn tx_done(s: Streams, p: Seq<SpecPending>, em: Emitted, x: u64) -> bool {
    0 < em.at(x).len() <= VARINT_MAX && !em.parts.contains(x) ==> s.fin_sent(x) || s.send_reset(x) || fin_waits(p, x)
}

/// h3 wrote a response on `x` it was not given in parts: it writes no more.
pub open spec fn over_said(h: SpecH3, em: Emitted, x: u64) -> bool {
    em.at(x).len() > 0 && !em.parts.contains(x) ==> h.v_closed() || h3_over(h, x)
}

/// Something of request stream `x`'s response exists: h3 emitted a byte of it, it is queued, or its FIN was written.
pub open spec fn tx_spoke(c: SpecConn, p: Seq<SpecPending>, em: Emitted, x: u64) -> bool {
    ||| em.at(x).len() > 0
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

/// Entry `e` holds the rest of what h3 emitted on its stream (`m`), unless the stream was reset.
pub open spec fn tx_entry(s: Streams, m: Seq<u8>, e: SpecPending) -> bool {
    s.send_reset(e.id) || m == s.wrote(e.id) + e.data.skip(e.off as int)
}

/// A FIN queued or written ends the response, of which there is some (`m`): h3 writes nothing after it, and it goes last.
pub open spec fn tx_fin(s: Streams, h: SpecH3, p: Seq<SpecPending>, m: Seq<u8>, x: u64) -> bool {
    &&& forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x && p[i].fin ==> m.len() > 0 && (h.v_closed() || h3_over(h, x))
    &&& s.fin_sent(x) ==> m.len() > 0 && !pq_has(p, x) && (h.v_closed() || h3_over(h, x))
}

/// Request stream `x`: what was written, what is queued and what h3 emitted (`m`). Stated while `m` fits a stream
/// (RFC 9000 §4.5: offsets are below 2^62), past which the transport refuses a write.
pub open spec fn tx_match(s: Streams, p: Seq<SpecPending>, m: Seq<u8>, x: u64) -> bool {
    m.len() <= VARINT_MAX ==> {
        &&& s.wrote(x).is_prefix_of(m)
        &&& forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x ==> tx_entry(s, m, p[i])
        &&& !pq_has(p, x) ==> s.send_reset(x) || s.wrote(x) == m
        &&& s.fin_sent(x) ==> s.wrote(x) == m
    }
}

/// Our own stream `x`: nothing ends it, and its first write is one the peer's limit allows (RFC 9000 §19.11).
pub open spec fn tx_own(c: SpecConn, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, x: u64) -> bool {
    &&& tx_spoke(c, p, em, x) ==> x == 3 && es is Some && es->0.ids_spec().local_uni_limit_spec() > 0
    &&& c.streams.streams matches Some(s) ==> tx_match(s, p, em.at(x), x) && own_unended(s, p, x)
}

/// No FIN is queued or written on stream `x` (RFC 9114 §6.2.1: "The sender MUST NOT close the control stream").
pub open spec fn own_unended(s: Streams, p: Seq<SpecPending>, x: u64) -> bool {
    &&& !s.fin_sent(x)
    &&& forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x ==> !p[i].fin
}

/// The invariant of stream `x`.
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
    if x % 4 != 0 {
        tx_own(c, es, p, em, x)
    } else {
        // A stream h3 tracks or answered has a receive history (so the transport holds its sending part).
        &&& tx_spoke(c, p, em, x) || (h.v_req_known(x) && !h.v_closed()) ==> es is Some && es->0.rx_spec(x).events.len() > 0
        &&& tx_spoke(c, p, em, x) ==> tx_settled(c, h, es->0, bt, ex, x)
        &&& over_said(h, em, x)
        &&& c.streams.streams matches Some(s) ==> tx_match(s, p, em.at(x), x) && tx_fin(s, h, p, em.at(x), x) && tx_done(s, p, em, x)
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
pub proof fn lemma_tx_kept_of(c0: SpecConn, c1: SpecConn, src: ISet<SpecFrame>, rst: Option<u64>, out: ISet<SpecFrame>)
    requires
        exists|stp: Option<u64>| #[trigger] conn_hist_by(c0, c1, src, None, out, stp),
        conn_peer_step(c0, c1) || conn_peer_step_by(c0, c1, None, rst),
    ensures
        conn_tx_kept(c0, c1),
{
    reveal(conn_tx_kept);
    reveal(hist_core);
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
            let stp = choose|stp: Option<u64>| #[trigger] conn_hist_by(c0, c1, src, None, out, stp);
            assert(hist_core(s0, s1, src, None, out, stp));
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
        h3s_es_next(c0, c1, es)->0.ids_spec().local_uni_limit_spec() >= es->0.ids_spec().local_uni_limit_spec(),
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
                    lemma_tx_match_kept(s0, s1, h, p, em.at(x), x);
                },
                (None, Some(s1)) => {
                    assert(es is None);
                    assert(s1.wrote(x).len() == 0);
                    assert(!tx_spoke(c0, p, em, x));
                    assert(s1.wrote(x) =~= em.at(x));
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
        tx_match(s0, p, m, x),
    ensures
        tx_match(s1, p, m, x),
        forall|em: Emitted| #[trigger] tx_done(s0, p, em, x) ==> tx_done(s1, p, em, x),
        tx_fin(s0, h, p, m, x) ==> tx_fin(s1, h, p, m, x),
        own_unended(s0, p, x) ==> own_unended(s1, p, x),
{
    if m.len() <= VARINT_MAX {
        assert forall|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x implies tx_entry(s1, m, p[i]) by {
            assert(tx_entry(s0, m, p[i]));
        }
    }
}

/// `accept`: nothing emitted, queued or written yet.
pub proof fn lemma_tx_accept(c0: SpecConn, c1: SpecConn, h: SpecH3, p: Seq<SpecPending>, em: Emitted)
    requires
        h3s_es_inv(c0, h, None),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        conn_tx_kept(c0, c1),
        h3s_tracks_none(h),
        p.len() == 0,
        forall|x: u64| (#[trigger] em.at(x)).len() == 0,
    ensures
        h3s_tx_all(c1, h, h3s_es_next(c0, c1, None), p, em, Seq::empty(), None),
{
    assert(h3s_tx_all(c0, h, None, p, em, Seq::empty(), None)) by {
        reveal(h3s_tx_all);
        assert forall|x: u64| #[trigger] tx_one(c0, h, None, p, em, Seq::empty(), None, x) by {
            assert(!h3s_tracks(h, x));
        }
    }
    lemma_tx_step(c0, c1, h, None, p);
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
            lemma_tx_match_kept(s0, s1, h, p, em.at(x), x);
        }
    }
}

/// `stream_release` of the exempt, drained stream: nothing written, no history changed, no exemption left.
pub proof fn lemma_tx_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_link(c0, es),
        conn_peer_inv(c1),
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
        id % 4 == 0 ==> h3s_drained(c0, es, id) && rx_of(bt, id).len() == 0,
        h3s_tx_all(c0, h, es, p, em, bt, Some(id)),
    ensures
        h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p, em, bt, None),
{
    let es1 = h3s_es_next(c0, c1, es);
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c1, h, es1, p, em, bt, None, x) by {
        assert(tx_one(c0, h, es, p, em, bt, Some(id), x));
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            lemma_quiet_writes(s0, s1);
            lemma_same_writes(s0, s1, x);
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            lemma_ended_same(s0, s1, x);
            assert(s0.is_released(x) ==> s1.is_released(x));
            lemma_tx_match_kept(s0, s1, h, p, em.at(x), x);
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

/// The exempt stream needs no exemption: h3 closed or tracks it, or it was released, or no event of it is left.
pub open spec fn tx_unex_ok(c: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64) -> bool {
    id % 4 == 0 && !h.v_closed() && !h.v_req_known(id) && es is Some ==> es->0.is_released(id) || (h3s_drained(c, es, id)
        && rx_of(bt, id).len() == 0)
}

/// The exempt stream is tracked, released, or has no event left: no exemption.
pub proof fn lemma_tx_unex(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_tx_all(c, h, es, p, em, bt, Some(id)),
        tx_unex_ok(c, h, es, bt, id),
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

/// An h3 call for stream `id` (an event of the batch, a send, or our control stream's): it lets go of no other stream, and
/// starts tracking no other.
pub proof fn lemma_tx_h3(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_tx_all(c, h0, es, p, em, bt, None),
        !h0.v_closed(),
        h3s_g1(h0, es),
        h3_spoken_kept(h0, h1),
        v_frame(h0, h1, Some(id)),
        // Newly tracked only by an event of the batch, on an unreleased stream.
        h1.v_req_known(id) && !h0.v_req_known(id) ==> es is Some && !es->0.is_released(id) && rx_of(bt, id).len() > 0
            && es->0.rx_spec(id).events.len() > 0,
    ensures
        h3s_tx_all(c, h1, es, p, em, bt, Some(id)),
        (h0.v_req_known(id) ==> h1.v_req_known(id)) ==> h3s_tx_all(c, h1, es, p, em, bt, None),
{
    assert forall|x: u64| #[trigger] tx_one(c, h1, es, p, em, bt, Some(id), x) by {
        lemma_tx_h3_one(c, h0, h1, es, p, em, bt, id, Some(id), x);
    }
    if h0.v_req_known(id) ==> h1.v_req_known(id) {
        assert forall|x: u64| #[trigger] tx_one(c, h1, es, p, em, bt, None, x) by {
            lemma_tx_h3_one(c, h0, h1, es, p, em, bt, id, None, x);
        }
    }
    reveal(h3s_tx_all);
}

/// `lemma_tx_h3` on request stream `x`, at exemption `ex`.
proof fn lemma_tx_h3_one(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    em: Emitted,
    bt: Seq<SpecStreamEvent>,
    id: u64,
    ex: Option<u64>,
    x: u64,
)
    requires
        h3s_tx_all(c, h0, es, p, em, bt, None),
        !h0.v_closed(),
        h3s_g1(h0, es),
        h3_spoken_kept(h0, h1),
        v_frame(h0, h1, Some(id)),
        h1.v_req_known(id) && !h0.v_req_known(id) ==> es is Some && !es->0.is_released(id) && rx_of(bt, id).len() > 0
            && es->0.rx_spec(id).events.len() > 0,
        ex == Some(id) || (ex is None && (h0.v_req_known(id) ==> h1.v_req_known(id))),
    ensures
        tx_one(c, h1, es, p, em, bt, ex, x),
{
    reveal(h3s_tx_all);
    assert(tx_one(c, h0, es, p, em, bt, None, x));
    if x != id {
        assert(h1.v_req_state(x) == h0.v_req_state(x));
    }
    assert(h0.v_req_known(x) && h3_spoken(h0, x) && !h1.v_closed() ==> h3_spoken(h1, x));
    assert(h0.v_req_known(x) && h3_over(h0, x) && !h1.v_closed() ==> h3_over(h1, x));
    if h0.v_req_known(x) {
        assert(h3s_tracks(h0, x));
        assert(!es->0.is_released(x));
    }
}

/// The glue may carry out h3's output `o` (at exemption `ex`): a write is on a request stream, which h3 counts as answered,
/// and as ended if `o` has FIN; and h3 never resets our control stream (RFC 9114 §6.2.1).
pub open spec fn tx_write_ok(h: SpecH3, ex: Option<u64>, o: SpecOutput) -> bool {
    &&& o is ResetStream ==> o->ResetStream_stream_id != 3
    &&& o is StreamWrite ==> {
        let x = o->StreamWrite_stream_id;
        &&& x % 4 == 0
        &&& ex == Some(x)
        &&& h.v_closed() || h3_spoken(h, x)
        &&& o->StreamWrite_fin ==> h.v_closed() || h3_over(h, x)
    }
}

/// Request stream `x` can take a write: the transport heard of it, and no FIN went out on it.
pub open spec fn tx_ready(c: SpecConn, es: Option<Streams>, x: u64) -> bool {
    &&& es is Some && es->0.rx_spec(x).events.len() > 0
    &&& c.streams.streams matches Some(s) ==> !s.fin_sent(x)
}

/// h3 was fed the batch's head, an event of stream `id`, and answered with `o`: its writes may join the queue.
pub proof fn lemma_tx_feed(
    c: SpecConn,
    h0: SpecH3,
    h1: SpecH3,
    es: Option<Streams>,
    p: Seq<SpecPending>,
    em: Emitted,
    rest: Seq<SpecStreamEvent>,
    id: u64,
    o: Seq<SpecOutput>,
)
    requires
        h3s_tx_all(c, h0, es, p, em, rest, None),
        h3s_es_inv(c, h0, es),
        !h0.v_closed(),
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
        h3_spoken_kept(h0, h1),
        v_frame(h0, h1, Some(id)),
        id % 4 == 0 ==> h3_answers(h0, h1, o),
        h3_writes_only(o, id),
        h3_resets_only(o, id),
        h3_writes_new(h0, h1, o),
        h3_quiet(h0, 3),
        id == 3 ==> forall|i: int| 0 <= i < o.len() ==> !(#[trigger] o[i] is ResetStream),
    ensures
        h3s_tx_all(c, h1, es, p, em, rest, Some(id)),
        forall|i: int| 0 <= i < o.len() ==> tx_write_ok(h1, Some(id), #[trigger] o[i]),
        id % 4 == 0 && h3_written(o, id) ==> tx_ready(c, es, id),
{
    assert forall|i: int| 0 <= i < o.len() implies tx_write_ok(h1, Some(id), #[trigger] o[i]) by {}
    lemma_batch_head(es, rest, id);
    assert(h3s_suf_one(es->0, rest, id));
    lemma_tx_h3(c, h0, h1, es, p, em, rest, id);
    if id % 4 == 0 && h3_written(o, id) {
        let i = choose|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite && o[i]->StreamWrite_stream_id == id;
        assert(!(h0.v_req_known(id) && h3_spoken(h0, id)));
        lemma_tx_unspoken(c, h0, es, p, em, rest, id);
    }
}

/// The application's response or body piece on request stream `id`, which was open for it: its write may join the queue.
pub proof fn lemma_tx_send(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, id: u64)
    requires
        h3s_tx_all(c, h0, es, p, em, Seq::empty(), None),
        h3s_g1(h0, es),
        !h0.v_closed(),
        h3_send_step(h0, h1, id),
        id % 4 == 0,
    ensures
        h3s_tx_all(c, h1, es, p, em, Seq::empty(), Some(id)),
        h1.v_req_state(id) == h0.v_req_state(id) ==> h3s_tx_all(c, h1, es, p, em, Seq::empty(), None),
        h0.v_req_known(id) && !h3_over(h0, id) ==> tx_ready(c, es, id),
{
    lemma_spoken_send(h0, h1, id);
    lemma_tx_h3(c, h0, h1, es, p, em, Seq::empty(), id);
    reveal(h3s_tx_all);
    assert(tx_one(c, h0, es, p, em, Seq::empty(), None, id));
}

/// `lemma_tx_send` where h3 was not closed or not: a closed h3 takes no send and moves nothing.
pub proof fn lemma_tx_call(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, id: u64)
    requires
        h3s_tx_all(c, h0, es, p, em, Seq::empty(), None),
        h3s_g1(h0, es),
        h3_send_step(h0, h1, id),
        id % 4 == 0,
    ensures
        h3s_tx_all(c, h1, es, p, em, Seq::empty(), Some(id)),
        h1.v_req_state(id) == h0.v_req_state(id) ==> h3s_tx_all(c, h1, es, p, em, Seq::empty(), None),
        !h0.v_closed() && h0.v_req_known(id) && !h3_over(h0, id) ==> tx_ready(c, es, id),
{
    if h0.v_closed() {
        reveal(h3s_tx_all);
        assert forall|x: u64| #[trigger] tx_one(c, h1, es, p, em, Seq::empty(), Some(id), x) by {
            assert(tx_one(c, h0, es, p, em, Seq::empty(), None, x));
        }
        assert forall|x: u64| #[trigger] tx_one(c, h1, es, p, em, Seq::empty(), None, x) by {
            assert(tx_one(c, h0, es, p, em, Seq::empty(), None, x));
        }
    } else {
        lemma_tx_send(c, h0, h1, es, p, em, id);
    }
}

/// One output's bytes, as `writes_on` counts them.
pub proof fn lemma_em_out(em: Said, o: SpecOutput, j: u64)
    ensures
        em_out(em, o)(j) == em(j) + writes_on(seq![o], j),
{
    let a = seq![o];
    assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
    assert(writes_on(a.drop_last(), j) == Seq::<u8>::empty());
    assert(a.last() == o);
    assert(em_out(em, o)(j) =~= em(j) + writes_on(a, j));
}

/// `o` writes only on stream `id`: nothing on another.
pub proof fn lemma_writes_none(o: Seq<SpecOutput>, id: u64, x: u64)
    requires
        h3_writes_only(o, id),
        x != id,
    ensures
        writes_on(o, x) == Seq::<u8>::empty(),
    decreases o.len(),
{
    if o.len() > 0 {
        assert(h3_writes_only(o.drop_last(), id)) by {
            assert forall|i: int| 0 <= i < o.drop_last().len() && (#[trigger] o.drop_last()[i]) is StreamWrite implies o.drop_last()[i]->StreamWrite_stream_id == id by {
                assert(o[i] is StreamWrite);
            }
        }
        lemma_writes_none(o.drop_last(), id, x);
        assert(o.last() == o[o.len() - 1]);
        assert(writes_on(o, x) =~= Seq::<u8>::empty());
    }
}

/// An h3 call for our control stream (`start`, `shutdown`), before its write joins the queue.
pub proof fn lemma_tx_ctrl(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted)
    requires
        h3s_tx_all(c, h0, es, p, em, Seq::empty(), None),
        !h0.v_closed(),
        h3s_g1(h0, es),
        v_frame(h0, h1, None),
    ensures
        h3s_tx_all(c, h1, es, p, em, Seq::empty(), None),
{
    lemma_spoken_frame(h0, h1);
    assert(h1.v_req_state(3) == h0.v_req_state(3));
    lemma_tx_h3(c, h0, h1, es, p, em, Seq::empty(), 3);
}

/// The invariant as callers read it (`h3s_bytes_ok`): over the view alone.
pub proof fn lemma_tx_bytes(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_tx_all(v.conn, v.h3, es, v.pending, v.em(), Seq::empty(), None),
        h3s_link(v.conn, es),
    ensures
        h3s_bytes_ok(v),
{
    reveal(h3s_tx_all);
    reveal(h3s_bytes_ok);
    assert forall|x: u64| #[trigger] h3s_bytes_on(v, x) by {
        assert(tx_one(v.conn, v.h3, es, v.pending, v.em(), Seq::empty(), None, x));
    }
}

/// One output more: what was emitted is still what the outputs so far wrote.
pub proof fn lemma_em_next(m0: Said, a: Seq<SpecOutput>, k: int, m1: Said)
    requires
        0 <= k < a.len(),
        h3s_em_step(m0, a.take(k), m1),
    ensures
        h3s_em_step(m0, a.take(k + 1), em_out(m1, a[k])),
{
    let b = a.take(k + 1);
    assert(b.drop_last() =~= a.take(k));
    assert(b.last() == a[k]);
    let m2 = em_out(m1, a[k]);
    assert forall|j: u64| #[trigger] m2(j) == m0(j) + writes_on(b, j) by {
        lemma_em_out(m1, a[k], j);
        let o = seq![a[k]];
        assert(o.drop_last() =~= Seq::<SpecOutput>::empty());
        assert(writes_on(o.drop_last(), j) == Seq::<u8>::empty());
        assert(o.last() == a[k]);
        assert(m1(j) == m0(j) + writes_on(a.take(k), j));
        assert(writes_on(b, j) =~= writes_on(a.take(k), j) + writes_on(o, j));
        assert(m2(j) =~= m0(j) + writes_on(b, j));
    }
}

/// No output: nothing emitted.
pub proof fn lemma_em_none(m0: Said)
    ensures
        h3s_em_step(m0, Seq::empty(), m0),
{
    assert forall|j: u64| #[trigger] m0(j) == m0(j) + writes_on(Seq::empty(), j) by {
        assert(m0(j) =~= m0(j) + Seq::<u8>::empty());
    }
}

/// h3 closed: it starts no response again.
pub proof fn lemma_tx_closed(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted)
    requires
        h3s_tx_all(c, h0, es, p, em, Seq::empty(), None),
        h1.v_closed(),
    ensures
        h3s_tx_all(c, h1, es, p, em, Seq::empty(), None),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h1, es, p, em, Seq::empty(), None, x) by {
        assert(tx_one(c, h0, es, p, em, Seq::empty(), None, x));
    }
}

/// The invariant reads the emitted bytes stream by stream.
pub proof fn lemma_tx_em(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em0: Emitted, em1: Emitted, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_tx_all(c, h, es, p, em0, bt, ex),
        forall|x: u64| #[trigger] em1.at(x) == em0.at(x),
        em1.parts == em0.parts,
    ensures
        h3s_tx_all(c, h, es, p, em1, bt, ex),
{
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, p, em1, bt, ex, x) by {
        assert(tx_one(c, h, es, p, em0, bt, ex, x));
        assert(em1.at(x) == em0.at(x));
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

/// Our control stream's bytes `e.data` emitted and queued, no entry of it waiting.
pub proof fn lemma_tx_push3(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em0: Emitted, em1: Emitted, e: SpecPending)
    requires
        h3s_tx_all(c, h, es, p, em0, Seq::empty(), None),
        !pq_has(p, 3),
        ctrl_ready(es),
        e.id == 3 && e.off == 0 && !e.fin,
        forall|x: u64| #[trigger] em1.at(x) == em_add(em0.to, 3, e.data)(x),
        em1.parts == em0.parts,
    ensures
        h3s_tx_all(c, h, es, p.push(e), em1, Seq::empty(), None),
{
    let o = SpecOutput::StreamWrite { stream_id: 3, data: e.data, fin: false };
    assert(h3s_out_entry(o) == e);
    lemma_tx_push(c, h, es, p, em0, o, Seq::empty(), None);
    lemma_tx_em(c, h, es, p.push(e), em_put(em0, o), em1, Seq::empty(), None);
}

/// Our control stream's bytes `d` emitted and joined to its waiting entry `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_tx_set3(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em0: Emitted, em1: Emitted, i: int, e: SpecPending, d: Seq<u8>)
    requires
        h3s_tx_all(c, h, es, p, em0, Seq::empty(), None),
        pq_ids_distinct(p),
        0 <= i < p.len(),
        p[i].id == 3,
        p[i].off <= p[i].data.len(),
        e == (SpecPending { data: p[i].data + d, ..p[i] }),
        forall|x: u64| #[trigger] em1.at(x) == em_add(em0.to, 3, d)(x),
        em1.parts == em0.parts,
    ensures
        h3s_tx_all(c, h, es, p.update(i, e), em1, Seq::empty(), None),
{
    reveal(h3s_tx_all);
    let q = p.update(i, e);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, q, em1, Seq::empty(), None, x) by {
        assert(tx_one(c, h, es, p, em0, Seq::empty(), None, x));
        assert(em1.at(x) == em_add(em0.to, 3, d)(x));
        assert(pq_has(q, x) == pq_has(p, x)) by {
            if pq_has(p, x) {
                let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x;
                assert(q[k].id == x);
            }
            if pq_has(q, x) {
                let k = choose|k: int| 0 <= k < q.len() && (#[trigger] q[k]).id == x;
                assert(p[k].id == x);
            }
        }
        assert forall|k: int| 0 <= k < q.len() && (#[trigger] q[k]).id == x && x != 3 implies q[k] == p[k] by {}
        if x == 3 {
            assert(pq_has(p, 3));
            assert(tx_spoke(c, p, em0, 3));
            assert forall|k: int| 0 <= k < q.len() && (#[trigger] q[k]).id == 3 implies k == i by {
                assert(k != i ==> p[k].id == 3);
                assert(!(k < i && pq_same(p, k, i)) && !(i < k && pq_same(p, i, k)));
            }
            if let Some(s) = c.streams.streams {
                assert(own_unended(s, q, 3));
                if em1.at(3).len() <= VARINT_MAX {
                    assert(tx_entry(s, em0.at(3), p[i]));
                    assert(e.data.skip(e.off as int) =~= p[i].data.skip(e.off as int) + d);
                    if !s.send_reset(3) {
                        assert(em1.at(3) =~= s.wrote(3) + e.data.skip(e.off as int));
                    }
                }
            }
        } else if let Some(s) = c.streams.streams {
            if x % 4 == 0 && fin_waits(p, x) {
                let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x && p[k].fin && p[k].off <= p[k].data.len();
                assert(q[k] == p[k]);
            }
            if em0.at(x).len() <= VARINT_MAX {
                assert forall|k: int| 0 <= k < q.len() && (#[trigger] q[k]).id == x implies tx_entry(s, em1.at(x), q[k]) by {
                    assert(tx_entry(s, em0.at(x), p[k]));
                }
            }
        }
    }
}

/// A push queues its own stream only.
proof fn lemma_has_push(p: Seq<SpecPending>, e: SpecPending, x: u64)
    ensures
        pq_has(p.push(e), x) == (pq_has(p, x) || e.id == x),
{
    let q = p.push(e);
    if pq_has(p, x) {
        let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x;
        assert(q[i].id == x);
    }
    if e.id == x {
        assert(q[p.len() as int].id == x);
    }
    if pq_has(q, x) && e.id != x {
        let i = choose|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == x;
        assert(p[i].id == x);
    }
}

/// What h3 emitted, after its output `o`.
pub open spec fn em_out(em: Said, o: SpecOutput) -> Said {
    if o is StreamWrite {
        em_add(em, o->StreamWrite_stream_id, o->StreamWrite_data)
    } else {
        em
    }
}

/// `em` with `d` emitted on `id`.
pub open spec fn em_add(em: Said, id: u64, d: Seq<u8>) -> Said {
    |x: u64| if x == id { em(x) + d } else { em(x) }
}

/// h3's write `o` joins the queue: on a request stream, one with no entry that can take it (`tx_ready`) and that h3 now
/// counts as answered (`tx_write_ok`).
pub proof fn lemma_tx_push(c: SpecConn, h: SpecH3, es: Option<Streams>, p: Seq<SpecPending>, em: Emitted, o: SpecOutput, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_tx_all(c, h, es, p, em, bt, ex),
        o is StreamWrite,
        // it ends no stream nothing was said on
        o->StreamWrite_fin ==> em.at(o->StreamWrite_stream_id).len() + o->StreamWrite_data.len() > 0,
        !pq_has(p, o->StreamWrite_stream_id),
        o->StreamWrite_stream_id % 4 == 0 ==> tx_write_ok(h, ex, o) && tx_ready(c, es, o->StreamWrite_stream_id),
        o->StreamWrite_stream_id % 4 != 0 ==> o->StreamWrite_stream_id == 3 && !o->StreamWrite_fin && ctrl_ready(es),
    ensures
        h3s_tx_all(c, h, es, p.push(h3s_out_entry(o)), em_put(em, o), bt, ex),
{
    reveal(h3s_tx_all);
    let e = h3s_out_entry(o);
    let q = p.push(e);
    let em1 = em_put(em, o);
    assert forall|x: u64| #[trigger] tx_one(c, h, es, q, em1, bt, ex, x) by {
        assert(tx_one(c, h, es, p, em, bt, ex, x));
        lemma_has_push(p, e, x);
        assert(e.data.skip(0) =~= e.data);
        {
            if let Some(s) = c.streams.streams {
                let m1 = em1.at(x);
                if x % 4 == 0 {
                    if fin_waits(p, x) {
                        let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == x && p[i].fin && p[i].off <= p[i].data.len();
                        assert(q[i] == p[i]);
                    }
                    if x == e.id && e.fin {
                        assert(q[p.len() as int] == e);
                    }
                    assert(tx_done(s, q, em1, x));
                }
                assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == x && q[i].fin implies x % 4 == 0 && m1.len() > 0 && (h.v_closed() || h3_over(h, x)) by {
                    if i < p.len() {
                        assert(p[i] == q[i]);
                    }
                }
                if m1.len() <= VARINT_MAX {
                    assert(em.at(x).len() <= m1.len());
                    assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == x implies tx_entry(s, m1, q[i]) by {
                        if i < p.len() {
                            assert(p[i].id == x);
                            assert(tx_entry(s, em.at(x), p[i]));
                        }
                    }
                }
            }
        }
    }
}

/// `PendQ::remove_id`: only stream `id`'s entry left.
pub proof fn lemma_tx_dropped(p0: Seq<SpecPending>, p1: Seq<SpecPending>, id: u64)
    requires
        !pq_has(p1, id),
        pq_has(p0, id) ==> exists|i: int| 0 <= i < p0.len() && p0[i].id == id && pq_swapped(p0, p1, i),
        !pq_has(p0, id) ==> p1 == p0,
    ensures
        forall|x: u64| x != id ==> #[trigger] pq_has(p1, x) == pq_has(p0, x),
        forall|x: u64| x != id && fin_waits(p0, x) ==> #[trigger] fin_waits(p1, x),
        forall|i: int| 0 <= i < p1.len() ==> p0.contains(#[trigger] p1[i]),
{
    if pq_has(p0, id) {
        let k = choose|k: int| 0 <= k < p0.len() && p0[k].id == id && pq_swapped(p0, p1, k);
        assert forall|i: int| 0 <= i < p1.len() implies p0.contains(#[trigger] p1[i]) by {
            assert(p1[i] == p0[pq_src(i, k, p0.len() - 1)]);
        }
        assert forall|x: u64| x != id && fin_waits(p0, x) implies #[trigger] fin_waits(p1, x) by {
            let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).id == x && p0[i].fin && p0[i].off <= p0[i].data.len();
            let j = if i == p0.len() - 1 { k } else { i };
            assert(p1[j] == p0[pq_src(j, k, p0.len() - 1)]);
            assert(p1[j].id == x && p1[j].fin);
        }
        assert forall|x: u64| x != id implies #[trigger] pq_has(p1, x) == pq_has(p0, x) by {
            if pq_has(p0, x) {
                let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).id == x;
                let j = if i == p0.len() - 1 { k } else { i };
                assert(p1[j] == p0[pq_src(j, k, p0.len() - 1)]);
                assert(p1[j].id == x);
            }
            if pq_has(p1, x) {
                let i = choose|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x;
                assert(p1[i] == p0[pq_src(i, k, p0.len() - 1)]);
            }
        }
    }
}

/// A connection op that writes nothing leaves a stream that can take a write so.
pub proof fn lemma_tx_ready_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        conn_tx_kept(c0, c1),
    ensures
        forall|y: u64| tx_ready(c0, es, y) ==> #[trigger] tx_ready(c1, h3s_es_next(c0, c1, es), y),
{
    reveal(conn_tx_kept);
    assert forall|y: u64| tx_ready(c0, es, y) implies #[trigger] tx_ready(c1, h3s_es_next(c0, c1, es), y) by {
        lemma_tx_rx(c0, c1, h, es, Seq::empty(), None, y);
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            lemma_same_writes(s0, s1, y);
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
        id != 3,
        h3s_tx_all(c0, h, es, p0, em, bt, ex),
        h3s_pend_ok(c0, h, es, p0),
        !pq_has(p1, id),
        forall|x: u64| x != id ==> #[trigger] pq_has(p1, x) == pq_has(p0, x),
        forall|x: u64| x != id && fin_waits(p0, x) ==> #[trigger] fin_waits(p1, x),
        forall|i: int| 0 <= i < p1.len() ==> p0.contains(#[trigger] p1[i]),
    ensures
        h3s_tx_all(c1, h, h3s_es_next(c0, c1, es), p1, em, bt, ex),
{
    lemma_rx_step_of_by(c0, c1, None, Some(id));
    lemma_tx_kept_of(c0, c1, ISet::empty(), Some(id), ISet::empty());
    lemma_tx_step(c0, c1, h, es, p0);
    let es1 = h3s_es_next(c0, c1, es);
    assert(h3s_tx_all(c1, h, es1, p0, em, bt, ex));
    reveal(h3s_tx_all);
    assert forall|x: u64| #[trigger] tx_one(c1, h, es1, p1, em, bt, ex, x) by {
        assert(tx_one(c1, h, es1, p0, em, bt, ex, x));
        if x != id {
            assert(pq_has(p1, x) == pq_has(p0, x));
            assert(fin_waits(p0, x) ==> fin_waits(p1, x));
        }
        assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x && p1[i].fin implies exists|j: int|
            0 <= j < p0.len() && p0[j] == p1[i] by {
            assert(p0.contains(p1[i]));
        }
        {
            if let Some(s1) = c1.streams.streams {
                if em.at(x).len() <= VARINT_MAX {
                    assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies tx_entry(s1, em.at(x), p1[i]) by {
                        let j = choose|j: int| 0 <= j < p0.len() && p0[j] == p1[i];
                        assert(tx_entry(s1, em.at(x), p0[j]));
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
        if x != id {
            lemma_front_other(p0, p1, x);
        } else {
            assert(pq_has(p0, id));
        }
        if es is Some {
            lemma_tx_rx(c0, c1, h, es, bt, None, x);
        }
        lemma_tx_flush_one(c0, c1, h, es, p0, p1, em, given, fin, r, x);
        if x % 4 == 0 {
            lemma_flush_done(c0, c1, h, es, p0, p1, em, given, fin, r, x);
        }
    }
}

/// ... and the end of its response is still written, queued, or never will be.
#[verifier::spinoff_prover]
proof fn lemma_flush_done(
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
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c0),
        conn_peer_inv(c1),
        x % 4 == 0,
        tx_one(c0, h, es, p0, em, Seq::empty(), None, x),
        h3s_pend_ok(c0, h, es, p0),
        pq_ids_distinct(p0),
        p0.len() > 0,
        p0[0].off + given <= p0[0].data.len(),
        x != p0[0].id && fin_waits(p0, x) ==> fin_waits(p1, x),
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
        c1.streams.streams matches Some(s1) ==> tx_match(s1, p1, em.at(x), x),
    ensures
        c1.streams.streams matches Some(s1) ==> tx_done(s1, p1, em, x),
{
    let e = p0[0];
    let id = e.id;
    reveal(peer_step_by);
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            assert(s0.fin_sent(x) ==> s1.fin_sent(x));
            assert(s0.send_reset(x) ==> s1.send_reset(x));
            if x == id && fin_waits(p0, x) {
                let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).id == x && p0[i].fin && p0[i].off <= p0[i].data.len();
                assert(pq_same(p0, 0, i));
                match r {
                    Ok(w) => {
                        if given == e.data.len() - e.off && w == given {
                            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_fin_written(c1, id);
                            crate::streams::lemma_fin_recorded(s1, id);
                        } else {
                            assert(p1.last() == p1[p1.len() - 1]);
                            assert(p1.last().id == x && p1.last().fin);
                        }
                    },
                    Err(_) => {
                        assert(h3s_entry_ok(c0, h, es, p0[0].id, p0[0].data.len()));
                        s0.lemma_removed_released();
                        lemma_refused_ended(s0, id, stream_write_len(c0, id, given));
                    },
                }
            }
        },
        (None, Some(s1)) => {
            assert(es is None);
        },
        _ => {},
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
        fin_waits(p0, x) ==> fin_waits(p1, x),
        forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x ==> i + 1 < p0.len() && p1[i] == p0[i + 1],
{
    if fin_waits(p0, x) {
        let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).id == x && p0[i].fin && p0[i].off <= p0[i].data.len();
        assert(p1[i - 1] == p0[i]);
    }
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
        c1.streams.streams matches Some(s1) ==> tx_match(s1, p1, em.at(x), x) && (x % 4 == 0 ==> tx_fin(s1, h, p1, em.at(x), x)) && (x % 4
            != 0 ==> own_unended(s1, p1, x)),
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
    reveal(hist_core);
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            assert(s1.fin_sent(x) ==> s0.fin_sent(x) || f == Some(x));
            assert(s0.send_reset(x) ==> s1.send_reset(x));
            assert(s0.fin_sent(x) ==> s1.fin_sent(x));
            assert(s1.wrote(x) == s0.wrote(x) + write_on(w, x));
            if x % 4 == 0 {
                lemma_flush_fin(s0, s1, h, p0, p1, em.at(x), f, x);
            } else {
                lemma_flush_unended(s0, s1, p0, p1, f, x);
            }
            let m = em.at(x);
            if m.len() <= VARINT_MAX {
                if x != id {
                    assert(s1.wrote(x) =~= s0.wrote(x));
                    assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies tx_entry(s1, m, p1[i]) by {
                        assert(tx_entry(s0, m, p0[i + 1]));
                    }
                } else {
                    assert(tx_entry(s0, m, p0[0]));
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
            assert(s1.wrote(x) =~= em.at(x));
        },
        _ => {},
    }
}

/// No FIN on our own stream `x` after one try of the front entry.
proof fn lemma_flush_unended(s0: Streams, s1: Streams, p0: Seq<SpecPending>, p1: Seq<SpecPending>, f: Option<u64>, x: u64)
    requires
        p0.len() > 0,
        own_unended(s0, p0, x),
        s1.fin_sent(x) ==> s0.fin_sent(x) || f == Some(x),
        f matches Some(y) ==> y == p0[0].id && p0[0].fin,
        p1 == p0.skip(1) || exists|off: nat| p1 == #[trigger] pq_rotated(p0, off),
    ensures
        own_unended(s1, p1, x),
{
    assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x implies !p1[i].fin by {
        if i + 1 < p0.len() {
            assert(p1[i] == p0[i + 1]);
        } else {
            assert(p0[0].id == x);
        }
    }
}

/// The FIN of stream `x` after one try of the front entry.
proof fn lemma_flush_fin(s0: Streams, s1: Streams, h: SpecH3, p0: Seq<SpecPending>, p1: Seq<SpecPending>, m: Seq<u8>, f: Option<u64>, x: u64)
    requires
        p0.len() > 0,
        pq_ids_distinct(p0),
        tx_fin(s0, h, p0, m, x),
        s1.fin_sent(x) ==> s0.fin_sent(x) || f == Some(x),
        f matches Some(y) ==> y == p0[0].id && p0[0].fin && p1 == p0.skip(1),
        p1 == p0.skip(1) || exists|off: nat| p1 == #[trigger] pq_rotated(p0, off),
        x != p0[0].id ==> pq_has(p1, x) == pq_has(p0, x),
    ensures
        tx_fin(s1, h, p1, m, x),
{
    if x == p0[0].id {
        assert(pq_has(p0, x));
    }
    assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x && p1[i].fin implies m.len() > 0 && (h.v_closed() || h3_over(h, x)) by {
        if i + 1 < p0.len() {
            assert(p1[i] == p0[i + 1]);
        } else {
            assert(p0[0].id == x && p0[0].fin);
        }
    }
    if f == Some(x) && pq_has(p1, x) {
        let i = choose|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == x;
        assert(pq_same(p0, 0, i + 1));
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
        p0[0].id % 4 == 0 || (p0[0].id == 3 && ctrl_ready(es)),
        c0.streams.streams == Some(s0),
        es == Some(s0),
        s0.wf(),
        h3s_pend_ok(c0, h, es, p0),
        pq_ids_distinct(p0),
        p0[0].off + given <= p0[0].data.len(),
        p0[0].id % 4 == 0 ==> s0.rx_spec(p0[0].id).events.len() > 0,
        em.at(p0[0].id).len() <= VARINT_MAX,
        tx_match(s0, p0, em.at(p0[0].id), p0[0].id),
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
        tx_match(s1, p1, em.at(p0[0].id), p0[0].id),
{
    let e = p0[0];
    let id = e.id;
    let m = em.at(id);
    let d = e.data.subrange(e.off as int, (e.off + given) as int);
    let rest = e.data.skip(e.off as int);
    assert(tx_entry(s0, m, p0[0]));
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
            if id == 3 {
                lemma_own_refused(s0, n);
            } else {
                lemma_refused_ended(s0, id, n);
            }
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
                assert forall|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).id == id implies tx_entry(s1, m, p1[i]) by {
                    if i < p1.len() - 1 {
                        assert(p0.skip(1)[i].id == id);
                    }
                }
            }
        },
    }
}

} // verus!
