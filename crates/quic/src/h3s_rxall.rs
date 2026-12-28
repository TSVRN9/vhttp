//! Master clause A, received bytes, in the glue: on every peer stream h3 is reading, the bytes h3 was fed are the bytes
//! of the stream's receive events less those still to feed, in order; and h3 never starts a stream again it let go of.
//! The transport's events carry the stream's bytes in order (`recv_inv`), so what h3 reads is a prefix of the stream.
//!
//! `h3s_rx_all` is part of `h3s_rel_all` (h3s_relall.rs): `bt` is the batch being fed, `ex` the stream whose event, the
//! batch's first, h3 has just taken.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::recv_stream::SpecStreamEvent;
use crate::streams::Streams;
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_req_ends::{lemma_empty_fine, lemma_fed_fine, lemma_settled_on, req_bad, req_settled};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::conn::{conn_peer_inv, conn_poll_step, conn_release_step, streams_fresh};
#[cfg(verus_keep_ghost)]
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_pend::*;
#[cfg(verus_keep_ghost)]
use crate::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{data_of, ends_stream, event_views, lemma_data_of_add, lemma_recv_inv, recv_event_ok, recv_events_ok};
#[cfg(verus_keep_ghost)]
use crate::streams::{ev_pushed, peer_rx, poll_steps, release_step, rx_event_id, rx_of, rx_same_but_take};
use h3::conn::Output;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_ctrl_ok, h3_inv};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::{v_frame, v_rejected_id, v_req_call, v_req_fed, v_uni_fed};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_glue::h3_send_step;

verus! {

/// `x`'s receive events still to feed: in the batch `bt`, or held by the connection.
pub open spec fn rx_left(c: SpecConn, bt: Seq<SpecStreamEvent>, x: u64) -> nat {
    rx_of(bt, x).len() + rx_of(event_views(c.streams.events), x).len()
}

/// `x`'s receive events h3 was fed.
pub open spec fn rx_fed(c: SpecConn, s: Streams, bt: Seq<SpecStreamEvent>, x: u64) -> Seq<SpecStreamEvent> {
    let h = s.rx_spec(x).events;
    h.take(h.len() - rx_left(c, bt, x))
}

/// The events end the stream.
pub open spec fn rx_over(evs: Seq<SpecStreamEvent>) -> bool {
    evs.len() > 0 && ends_stream(evs.last())
}

/// While h3 may still answer request stream `x`, fed the events `f`: they hold no reset by the client and no error of the request, h3 reads them on
/// or has seen the end, and no GOAWAY of ours has turned the request away: it is one accepted.
pub open spec fn open_fits(h: SpecH3, f: Seq<SpecStreamEvent>, x: u64) -> bool {
    h.v_req_known(x) && h.v_req_state(x)->0.send_open ==> {
        &&& h.v_req_receiving(x) || h.v_req_state(x)->0.fin_seen
        &&& f.len() > 0 && !(f.last() is Reset)
        &&& h3::conn::req_err(data_of(f), rx_over(f)) is None
        &&& h.v_highest_accepted() matches Some(t) && x <= t
        // It owes an answer, or is owed the rest of the request.
        &&& h3::api_spec::h3_silent::h3_silent(h, x)
    }
}

/// The highest request accepted never falls.
pub open spec fn top_kept(h0: SpecH3, h1: SpecH3) -> bool {
    h0.v_highest_accepted() matches Some(t) ==> h1.v_highest_accepted() matches Some(u) && t <= u
}

/// The events `f` carry no byte and no FIN.
pub open spec fn rx_unread(f: Seq<SpecStreamEvent>) -> bool {
    data_of(f).len() == 0 && !(rx_over(f) && f.last() is Data)
}

/// The bytes of the events `f` are read to the stream's end.
pub open spec fn rx_fin(f: Seq<SpecStreamEvent>) -> bool {
    rx_over(f) && f.last() is Data
}

/// h3, open, let no connection error in the bytes of request stream `x` pass: they are none (RFC 9114 §4.1), and h3 lets go of the stream
/// only where it ends or its bytes settle what it is (`req_settled`). A stream it rejects, after our GOAWAY, it does not judge.
pub open spec fn rx_judged(h: SpecH3, f: Seq<SpecStreamEvent>, x: u64) -> bool {
    v_rejected_id(h, x) || {
        &&& !req_bad(data_of(f), rx_fin(f))
        &&& h.v_req_known(x) && !h.v_req_receiving(x) ==> rx_over(f) || req_settled(data_of(f))
    }
}

/// h3 on stream `x`, fed the events `f`.
/// - A request stream it reads: exactly their bytes. One it handed to the application, or stopped reading: a prefix of
///   them. Its FIN is seen only if they end the stream.
/// - A stream it does not track: nothing was fed, or the stream ended (or it is rejected, after our GOAWAY).
/// - The last request it accepted: it read something of it.
/// - Its bytes are no connection error (`rx_judged`).
/// - A peer uni stream it tracks: exactly their bytes, and they do not end it.
pub open spec fn rx_h3(h: SpecH3, f: Seq<SpecStreamEvent>, x: u64) -> bool {
    &&& x % 4 == 0 ==> {
        &&& h.v_req_receiving(x) ==> h.v_req_hist(x).0 == data_of(f)
        &&& h.v_req_known(x) && h.v_req_state(x)->0.head ==> h.v_req_hist(x).0.is_prefix_of(data_of(f))
        &&& h.v_req_known(x) ==> (h.v_req_state(x)->0.fin_seen <==> rx_over(f))
        &&& !h.v_req_known(x) && f.len() > 0 ==> rx_over(f) || v_rejected_id(h, x)
        &&& open_fits(h, f, x)
        &&& rx_unread(f) ==> h.v_highest_accepted() != Some(x)
        &&& rx_judged(h, f, x)
    }
    &&& x % 4 == 2 ==> {
        &&& h.v_uni_known(x) ==> h.v_uni_hist(x).0 == data_of(f) && !rx_over(f)
        &&& !h.v_uni_known(x) && f.len() > 0 ==> rx_over(f)
    }
}

/// No event is left and none will come: the connection has ended (it may have dropped the events it still held, N8).
pub open spec fn rx_gone(c: SpecConn, bt: Seq<SpecStreamEvent>) -> bool {
    c.streams.streams is None && c.streams.events.len() == 0 && bt.len() == 0
}

/// h3 was fed the first `k` of `x`'s receive events.
pub open spec fn rx_upto(h: SpecH3, s: Streams, k: int, x: u64) -> bool {
    0 <= k <= s.rx_spec(x).events.len() && rx_h3(h, s.rx_spec(x).events.take(k), x)
}

/// The invariant of stream `x` (`gone`: `rx_gone`, past which only that h3 was fed the first of the events is said).
pub open spec fn rx_one(c: SpecConn, h: SpecH3, es: Option<Streams>, gone: bool, bt: Seq<SpecStreamEvent>, x: u64) -> bool {
    match es {
        Some(s) => if gone {
            exists|k: int| #[trigger] rx_upto(h, s, k, x)
        } else {
            rx_upto(h, s, s.rx_spec(x).events.len() - rx_left(c, bt, x), x)
        },
        None => rx_of(bt, x).len() == 0 && h.v_highest_accepted() != Some(x),
    }
}

/// The batch as h3 sees it on `x`: past its first event if that is the one h3 has just taken.
pub open spec fn rx_bt(bt: Seq<SpecStreamEvent>, ex: Option<u64>, x: u64) -> Seq<SpecStreamEvent> {
    if ex == Some(x) && bt.len() > 0 {
        bt.skip(1)
    } else {
        bt
    }
}

/// While h3 is open, every stream meets it.
#[verifier::opaque]
pub open spec fn h3s_rx_all(c: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, ex: Option<u64>) -> bool {
    !h.v_closed() ==> forall|x: u64| #[trigger] rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, ex, x), x)
}

/// No streams yet and nothing to feed (`accept`).
pub proof fn lemma_rx_none(c: SpecConn, h: SpecH3, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        bt.len() == 0,
        h.v_highest_accepted() is None,
    ensures
        h3s_rx_all(c, h, None, bt, ex),
{
    reveal(h3s_rx_all);
    assert forall|x: u64| #[trigger] rx_one(c, h, None, rx_gone(c, bt), rx_bt(bt, ex, x), x) by {
        assert(rx_of(bt, x) =~= Seq::<SpecStreamEvent>::empty());
    }
}

/// A closed h3 is not read.
pub proof fn lemma_rx_closed(c: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h.v_closed(),
    ensures
        h3s_rx_all(c, h, es, bt, ex),
{
    reveal(h3s_rx_all);
}

/// The exemption says nothing when the batch is empty or its first event is no receive event.
pub proof fn lemma_rx_ex(c: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        bt.len() == 0 || rx_event_id(bt[0]) != Some(id),
    ensures
        h3s_rx_all(c, h, es, bt, None) == h3s_rx_all(c, h, es, bt, Some(id)),
{
    reveal(h3s_rx_all);
    if bt.len() > 0 {
        lemma_rx_of_skip(bt, id);
    }
    assert(rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, None, id), id) == rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, Some(id), id), id));
    assert forall|x: u64| rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, None, x), x) == rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, Some(id), x), x) by {}
    if h3s_rx_all(c, h, es, bt, None) && !h.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, Some(id), x), x) by {
            assert(rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, None, x), x));
        }
    }
    if h3s_rx_all(c, h, es, bt, Some(id)) && !h.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, None, x), x) by {
            assert(rx_one(c, h, es, rx_gone(c, bt), rx_bt(bt, Some(id), x), x));
        }
    }
}

/// Past the batch's first event, which h3 took (or which is no receive event).
pub proof fn lemma_rx_skip(c: SpecConn, h: SpecH3, es: Option<Streams>, rk: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        rk.len() > 0,
        rx_event_id(rk[0]) is Some ==> rx_event_id(rk[0]) == ex,
        h3s_rx_all(c, h, es, rk, ex),
    ensures
        h3s_rx_all(c, h, es, rk.skip(1), None),
{
    reveal(h3s_rx_all);
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c, h, es, rx_gone(c, rk.skip(1)), rx_bt(rk.skip(1), None, x), x) by {
            assert(rx_one(c, h, es, rx_gone(c, rk), rx_bt(rk, ex, x), x));
            lemma_rx_of_skip(rk, x);
        }
    }
}

/// An op that leaves the streams alone.
pub proof fn lemma_rx_same(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        c1.streams == c0.streams,
        h3s_rx_all(c0, h, es, bt, ex),
    ensures
        h3s_rx_all(c1, h, es, bt, ex),
{
    reveal(h3s_rx_all);
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c1, h, es, rx_gone(c1, bt), rx_bt(bt, ex, x), x) by {
            assert(rx_one(c0, h, es, rx_gone(c0, bt), rx_bt(bt, ex, x), x));
        }
    }
}

/// A connection op (`h3s_rx_step`) keeps it: the events it adds are held, so what was fed is unchanged.
pub proof fn lemma_rx_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, ex: Option<u64>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        h3s_rx_all(c0, h, es, bt, ex),
    ensures
        h3s_rx_all(c1, h, h3s_es_next(c0, c1, es), bt, ex),
{
    reveal(h3s_rx_all);
    let es1 = h3s_es_next(c0, c1, es);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    if !h.v_closed() {
        lemma_es_step(c0, c1, h, es);
        assert(v1 == v0 + n);
        assert forall|x: u64| #[trigger] rx_one(c1, h, es1, rx_gone(c1, bt), rx_bt(bt, ex, x), x) by {
            let b = rx_bt(bt, ex, x);
            assert(rx_one(c0, h, es, rx_gone(c0, bt), b, x));
            lemma_rx_of_add(v0, n, x);
            match es {
                Some(s0) => {
                    if c0.streams.streams is None {
                        // An ended connection takes no more events.
                        assert(c1.streams.streams is None);
                        assert(es1 == es);
                        assert(n.len() == 0);
                        assert(v1 =~= v0);
                        assert(rx_gone(c1, bt) == rx_gone(c0, bt));
                        assert(rx_left(c1, b, x) == rx_left(c0, b, x));
                    } else {
                        let s1 = es1->0;
                        assert(peer_rx(s0, s1, n));
                        let e0 = s0.rx_spec(x).events;
                        let e1 = s1.rx_spec(x).events;
                        assert(e1 == e0 + rx_of(n, x));
                        let k = e0.len() - rx_left(c0, b, x);
                        assert(rx_left(c1, b, x) == rx_left(c0, b, x) + rx_of(n, x).len());
                        assert(rx_upto(h, s0, k, x));
                        assert(e1.take(k) =~= e0.take(k));
                        assert(rx_upto(h, s1, k, x));
                        assert(k == e1.len() - rx_left(c1, b, x));
                    }
                },
                None => {
                    if let Some(s1) = es1 {
                        let s = choose|s: Streams| streams_fresh(s) && #[trigger] peer_rx(s, s1, n);
                        assert(s.rx_spec(x).events.len() == 0);
                        assert(s1.rx_spec(x).events == s.rx_spec(x).events + rx_of(n, x));
                        assert(v0.len() == 0);
                        assert(rx_of(v0, x).len() == 0);
                        assert(rx_left(c1, b, x) == s1.rx_spec(x).events.len());
                        assert(rx_fed(c1, s1, b, x).len() == 0);
                        assert(!h3s_tracks(h, x));
                        lemma_empty_fine(false);
                        assert(data_of(rx_fed(c1, s1, b, x)) =~= Seq::<u8>::empty());
                    }
                },
            }
        }
    }
}

/// An ended connection dropped the events it held (N8): what h3 was fed is still the first of each stream's events.
pub proof fn lemma_rx_clear(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        c0.streams.streams is None,
        c1.streams.streams is None,
        c1.streams.events.len() == 0,
        h3s_rx_all(c0, h, es, Seq::empty(), None),
    ensures
        h3s_rx_all(c1, h, es, Seq::empty(), None),
{
    reveal(h3s_rx_all);
    let e = Seq::<SpecStreamEvent>::empty();
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c1, h, es, rx_gone(c1, e), rx_bt(e, None, x), x) by {
            assert(rx_one(c0, h, es, rx_gone(c0, e), rx_bt(e, None, x), x));
            if let Some(s) = es {
                if !rx_gone(c0, e) {
                    assert(rx_upto(h, s, s.rx_spec(x).events.len() - rx_left(c0, e, x), x));
                }
            }
        }
    }
}

/// `poll_stream_events`: the events held become the batch.
pub proof fn lemma_rx_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_link(c0, es),
        conn_poll_step(c0, c1),
        c1.streams.events.len() == 0,
        h3s_rx_all(c0, h, es, Seq::empty(), None),
    ensures
        h3s_rx_all(c1, h, h3s_es_next(c0, c1, es), event_views(c0.streams.events), None),
{
    reveal(h3s_rx_all);
    let es1 = h3s_es_next(c0, c1, es);
    let v0 = event_views(c0.streams.events);
    assert(event_views(c1.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c1, h, es1, rx_gone(c1, v0), rx_bt(v0, None, x), x) by {
            assert(rx_one(c0, h, es, rx_gone(c0, Seq::empty()), rx_bt(Seq::empty(), None, x), x));
            assert(rx_of(Seq::<SpecStreamEvent>::empty(), x) =~= Seq::<SpecStreamEvent>::empty());
            lemma_poll_same(c0, c1, es, x);
            if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
                assert(poll_steps(s0, s1, v0));
                assert(rx_same_but_take(s0.rx_spec(x), s1.rx_spec(x)));
                assert(rx_fed(c1, s1, v0, x) =~= rx_fed(c0, s0, Seq::empty(), x));
            }
            if es is None {
                assert(v0 =~= Seq::<SpecStreamEvent>::empty());
            }
        }
    }
}

/// `stream_release`: no history changed.
pub proof fn lemma_rx_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        conn_release_step(c0, c1, id),
        c1.streams.events == c0.streams.events,
        h3s_link(c0, es),
        h3s_rx_all(c0, h, es, bt, None),
    ensures
        h3s_rx_all(c1, h, h3s_es_next(c0, c1, es), bt, None),
{
    reveal(h3s_rx_all);
    let es1 = h3s_es_next(c0, c1, es);
    if !h.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c1, h, es1, rx_gone(c1, bt), rx_bt(bt, None, x), x) by {
            assert(rx_one(c0, h, es, rx_gone(c0, bt), rx_bt(bt, None, x), x));
            if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
                assert(release_step(s0, s1, id));
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
            }
        }
    }
}

/// A rejected request stream stays rejected: our GOAWAY's id never grows (RFC 9114 §5.2).
pub open spec fn rx_rejected_kept(h0: SpecH3, h1: SpecH3) -> bool {
    top_kept(h0, h1) && forall|x: u64| #[trigger] v_rejected_id(h0, x) ==> v_rejected_id(h1, x)
}

proof fn lemma_rx_h3_frame(h0: SpecH3, h1: SpecH3, f: Seq<SpecStreamEvent>, ex: Option<u64>, x: u64)
    requires
        v_frame(h0, h1, ex),
        rx_rejected_kept(h0, h1),
        h1.v_highest_accepted() == h0.v_highest_accepted() || h1.v_highest_accepted() == ex,
        ex != Some(x),
        rx_h3(h0, f, x),
    ensures
        rx_h3(h1, f, x),
{
    assert(h1.v_req_state(x) == h0.v_req_state(x) && h1.v_uni_known(x) == h0.v_uni_known(x) && h1.v_req_hist(x)
        == h0.v_req_hist(x) && h1.v_uni_hist(x) == h0.v_uni_hist(x));
    if v_rejected_id(h0, x) {
        assert(v_rejected_id(h1, x));
    }
}

/// What keeps `rx_h3` on every run of events keeps the invariant of `x`.
proof fn lemma_rx_one_h3(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, gone: bool, b: Seq<SpecStreamEvent>, x: u64)
    requires
        rx_one(c, h0, es, gone, b, x),
        h1.v_highest_accepted() == Some(x) ==> h0.v_highest_accepted() == Some(x),
        forall|f: Seq<SpecStreamEvent>| rx_h3(h0, f, x) ==> #[trigger] rx_h3(h1, f, x),
    ensures
        rx_one(c, h1, es, gone, b, x),
{
    if let Some(s) = es {
        let k = if gone {
            choose|k: int| #[trigger] rx_upto(h0, s, k, x)
        } else {
            s.rx_spec(x).events.len() - rx_left(c, b, x)
        };
        assert(rx_upto(h0, s, k, x));
        assert(rx_h3(h1, s.rx_spec(x).events.take(k), x));
        assert(rx_upto(h1, s, k, x));
    }
}

/// The GOAWAY ids only got longer, and never increase.
pub proof fn lemma_rx_goaway(h0: SpecH3, h1: SpecH3)
    requires
        h1.v_goaways().len() >= h0.v_goaways().len(),
        h1.v_goaways().take(h0.v_goaways().len() as int) == h0.v_goaways(),
        h3_ctrl_ok(h1),
        top_kept(h0, h1),
    ensures
        rx_rejected_kept(h0, h1),
{
    reveal(h3_ctrl_ok);
    let (g0, g1) = (h0.v_goaways(), h1.v_goaways());
    if g0.len() > 0 {
        assert(g0.last() == g1[g0.len() - 1]);
    }
}

/// h3 moved no stream (`start`, `shutdown`).
pub proof fn lemma_rx_frame(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>)
    requires
        h3s_rx_all(c, h0, es, bt, None),
        v_frame(h0, h1, None),
        rx_rejected_kept(h0, h1),
        h1.v_highest_accepted() == h0.v_highest_accepted(),
        h0.v_closed() ==> h1.v_closed(),
    ensures
        h3s_rx_all(c, h1, es, bt, None),
{
    reveal(h3s_rx_all);
    if !h1.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c, h1, es, rx_gone(c, bt), rx_bt(bt, None, x), x) by {
            assert(rx_one(c, h0, es, rx_gone(c, bt), rx_bt(bt, None, x), x));
            assert forall|f: Seq<SpecStreamEvent>| rx_h3(h0, f, x) implies #[trigger] rx_h3(h1, f, x) by {
                lemma_rx_h3_frame(h0, h1, f, None, x);
            }
            lemma_rx_one_h3(c, h0, h1, es, rx_gone(c, bt), rx_bt(bt, None, x), x);
        }
    }
}

/// What an application call leaves of its own request stream: the history and the receiving part, and the stream is
/// dropped only once its FIN was seen.
pub open spec fn rx_send_kept(h0: SpecH3, h1: SpecH3, id: u64) -> bool {
    &&& v_frame(h0, h1, Some(id))
    &&& h1.v_goaways() == h0.v_goaways()
    &&& h1.v_highest_accepted() == h0.v_highest_accepted()
    &&& h0.v_closed() ==> h1.v_closed()
    &&& h1.v_req_hist(id) == h0.v_req_hist(id)
    &&& h1.v_req_receiving(id) == h0.v_req_receiving(id)
    &&& h1.v_req_known(id) ==> h0.v_req_known(id) && h1.v_req_state(id)->0.head == h0.v_req_state(id)->0.head
        && h1.v_req_state(id)->0.fin_seen == h0.v_req_state(id)->0.fin_seen && (h1.v_req_state(id)->0.send_open ==> h0.v_req_state(id)->0.send_open)
    &&& h0.v_req_known(id) && !h1.v_req_known(id) && !h1.v_closed() ==> h0.v_req_state(id)->0.fin_seen
}

/// An application call on request stream `id`, or a STOP_SENDING of it: h3 read nothing.
pub proof fn lemma_rx_send(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        h3s_rx_all(c, h0, es, bt, None),
        rx_send_kept(h0, h1, id),
        id % 4 != 2,
    ensures
        h3s_rx_all(c, h1, es, bt, None),
{
    reveal(h3s_rx_all);
    if !h1.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c, h1, es, rx_gone(c, bt), rx_bt(bt, None, x), x) by {
            assert(rx_one(c, h0, es, rx_gone(c, bt), rx_bt(bt, None, x), x));
            assert forall|f: Seq<SpecStreamEvent>| rx_h3(h0, f, x) implies #[trigger] rx_h3(h1, f, x) by {
                if x != id {
                    lemma_rx_h3_frame(h0, h1, f, Some(id), x);
                } else {
                    assert(v_rejected_id(h1, x) == v_rejected_id(h0, x));
                }
            }
            lemma_rx_one_h3(c, h0, h1, es, rx_gone(c, bt), rx_bt(bt, None, x), x);
        }
    }
}

/// The batch's first event is the next of `id`'s events to feed; it ends the stream only as the last of them all, and
/// nothing fed before it did.
pub proof fn lemma_rx_next(c: SpecConn, s: Streams, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        s.wf(),
        bt.len() > 0,
        rx_event_id(bt[0]) == Some(id),
        h3s_suf_one(s, bt, id),
        c.streams.events.len() == 0,
    ensures
        rx_left(c, bt.skip(1), id) + 1 == rx_left(c, bt, id) <= s.rx_spec(id).events.len(),
        rx_fed(c, s, bt.skip(1), id) == rx_fed(c, s, bt, id).push(bt[0]),
        !rx_over(rx_fed(c, s, bt, id)),
        bt[0] matches SpecStreamEvent::Data { data, fin, .. } ==> data.len() > 0 || fin,
        data_of(rx_fed(c, s, bt.skip(1), id)) == data_of(rx_fed(c, s, bt, id)) + match bt[0] {
            SpecStreamEvent::Data { data, .. } => data,
            _ => Seq::empty(),
        },
{
    let h = s.rx_spec(id).events;
    let r = rx_of(bt, id);
    let r1 = rx_of(bt.skip(1), id);
    assert(event_views(c.streams.events) =~= Seq::<SpecStreamEvent>::empty());
    assert(rx_of(event_views(c.streams.events), id).len() == 0);
    lemma_rx_of_add(bt.take(1), bt.skip(1), id);
    assert(bt.take(1) + bt.skip(1) =~= bt);
    assert(bt.take(1).drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(bt.take(1).last() == bt[0]);
    assert(rx_of(Seq::<SpecStreamEvent>::empty(), id) =~= Seq::<SpecStreamEvent>::empty());
    assert(rx_of(bt.take(1), id) =~= seq![bt[0]]);
    assert(r =~= seq![bt[0]] + r1);
    let k = h.len() - r.len();
    assert(h.subrange(k, h.len() as int)[0] == r[0]);
    assert(h[k] == bt[0]);
    let f = rx_fed(c, s, bt, id);
    assert(f == h.take(k));
    assert(rx_fed(c, s, bt.skip(1), id) =~= f.push(bt[0]));
    s.lemma_rx_history();
    assert(recv_events_ok(h, id));
    assert(recv_event_ok(h[k], id, k == h.len() - 1));
    if rx_over(f) {
        assert(f.last() == h[k - 1]);
        assert(recv_event_ok(h[k - 1], id, k - 1 == h.len() - 1));
        assert(false);
    }
    assert(f.push(bt[0]) =~= f + seq![bt[0]]);
    lemma_data_of_add(f, seq![bt[0]]);
    reveal_with_fuel(data_of, 2);
    assert(seq![bt[0]].drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(data_of(seq![bt[0]]) =~= match bt[0] {
        SpecStreamEvent::Data { data, .. } => data,
        _ => Seq::empty(),
    });
}

/// h3's step on `id` for the batch's first event, given what it means for `id`; the other streams are framed.
proof fn lemma_rx_feed(c: SpecConn, h0: SpecH3, h1: SpecH3, s: Streams, bt: Seq<SpecStreamEvent>, id: u64)
    requires
        s.wf(),
        bt.len() > 0,
        rx_event_id(bt[0]) == Some(id),
        h3s_suf_one(s, bt, id),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3s_rx_all(c, h0, Some(s), bt, None),
        v_frame(h0, h1, Some(id)),
        h1.v_goaways() == h0.v_goaways(),
        top_kept(h0, h1),
        h1.v_highest_accepted() == h0.v_highest_accepted() || h1.v_highest_accepted() == Some(id),
        rx_h3(h0, rx_fed(c, s, bt, id), id) && !h1.v_closed() ==> rx_h3(h1, rx_fed(c, s, bt.skip(1), id), id),
    ensures
        h3s_rx_all(c, h1, Some(s), bt, Some(id)),
{
    reveal(h3s_rx_all);
    if !h1.v_closed() {
        assert forall|x: u64| #[trigger] rx_one(c, h1, Some(s), rx_gone(c, bt), rx_bt(bt, Some(id), x), x) by {
            assert(rx_one(c, h0, Some(s), rx_gone(c, bt), rx_bt(bt, None, x), x));
            if x != id {
                lemma_rx_h3_frame(h0, h1, rx_fed(c, s, bt, x), Some(id), x);
            } else {
                lemma_rx_next(c, s, bt, id);
            }
        }
    }
}

/// What `on_stream_data` judged of request stream `id`, fed the events `f0` before and `f1` with it.
#[verifier::spinoff_prover]
proof fn lemma_judged_data(h0: SpecH3, h1: SpecH3, f0: Seq<SpecStreamEvent>, f1: Seq<SpecStreamEvent>, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        !h0.v_closed() && !h1.v_closed(),
        id % 4 == 0,
        rx_h3(h0, f0, id),
        !rx_over(f0),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        data_of(f1) == data_of(f0) + data,
        rx_fin(f1) == fin,
        fin ==> rx_over(f1),
        f0.len() == 0 ==> data_of(f0) == Seq::<u8>::empty(),
    ensures
        rx_judged(h1, f1, id),
{
    let o = h3::conn::added(Seq::<Output>::empty(), o1);
    let b = data_of(f0);
    if !v_rejected_id(h0, id) {
        if h0.v_req_known(id) && !h0.v_req_receiving(id) {
            lemma_settled_on(b, data, fin);
        } else {
            if !h0.v_req_known(id) {
                assert(b + data =~= data);
            }
            assert(v_req_fed(h0, h1, id, data, fin, o));
            assert(h1.v_req_hist(id).0 =~= b + data);
            lemma_fed_fine(h0, h1, id, data, fin, o);
        }
    }
}

/// `on_stream_data` on the batch's first event.
pub proof fn lemma_rx_data(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        es is Some,
        es->0.wf(),
        bt.len() > 0,
        bt[0] == (SpecStreamEvent::Data { id, data, fin }),
        h3s_batch_ok(es, bt),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3s_rx_all(c, h0, es, bt, None),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
    ensures
        h3s_rx_all(c, h1, es, bt, Some(id)),
{
    let s = es->0;
    assert(h3s_suf_one(s, bt, id));
    lemma_rx_next(c, s, bt, id);
    let f0 = rx_fed(c, s, bt, id);
    let f1 = rx_fed(c, s, bt.skip(1), id);
    if rx_h3(h0, f0, id) && !h1.v_closed() {
        assert(f1.last() == bt[0]);
        assert(rx_over(f1) == fin);
        assert(f0.len() == 0 ==> data_of(f0) == Seq::<u8>::empty());
        assert(data_of(f0).is_prefix_of(data_of(f1)));
        if id % 4 == 0 {
            h3::api_spec::h3_silent::lemma_open_data(h0, h1, id, data, fin, o1);
            assert(v_rejected_id(h1, id) == v_rejected_id(h0, id));
            if h0.v_req_receiving(id) {
                assert(h1.v_req_hist(id).0 == data_of(f1));
            } else if !h0.v_req_known(id) && !v_rejected_id(h0, id) {
                assert(f0.len() == 0);
                assert(h1.v_req_hist(id).0 == data_of(f1));
            }
            lemma_judged_data(h0, h1, f0, f1, id, data, fin, o1);
        }
        if id % 4 == 2 && !h0.v_uni_known(id) {
            assert(f0.len() == 0);
        }
        assert(rx_h3(h1, f1, id));
    }
    lemma_rx_feed(c, h0, h1, s, bt, id);
}

/// `on_stream_reset` on the batch's first event.
pub proof fn lemma_rx_reset(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        es is Some,
        es->0.wf(),
        bt.len() > 0,
        bt[0] == (SpecStreamEvent::Reset { id, code }),
        h3s_batch_ok(es, bt),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3s_rx_all(c, h0, es, bt, None),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
    ensures
        h3s_rx_all(c, h1, es, bt, Some(id)),
{
    let s = es->0;
    assert(h3s_suf_one(s, bt, id));
    lemma_rx_next(c, s, bt, id);
    let f1 = rx_fed(c, s, bt.skip(1), id);
    assert(f1.last() == bt[0]);
    assert(rx_over(f1));
    if !h1.v_closed() {
        if id % 4 == 2 && h1.v_uni_known(id) {
            assert(h0.v_uni_known(id));
            assert(h3::conn::added(Seq::<Output>::empty(), o1)[0] is CloseConnection);
        }
        assert(data_of(f1) =~= data_of(rx_fed(c, s, bt, id)));
    }
    lemma_rx_feed(c, h0, h1, s, bt, id);
}

// =============================================================================
// Over the view: what callers of `H3ServerApi` read
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# Endpoints MUST be able to deliver stream data to an application as an
//# ordered byte stream.
/// What HTTP/3 has read of peer stream `x` of an open connection: how many bytes, and whether to its FIN. Its bytes are
/// the first of the stream's, in order (`lemma_read_prefix`).
pub open spec fn h3s_read(v: SpecH3Server, x: u64) -> (nat, bool) {
    match v.conn.streams.streams {
        Some(s) => {
            let f = rx_fed(v.conn, s, Seq::empty(), x);
            (data_of(f).len(), rx_fin(f))
        },
        None => (0, false),
    }
}

/// h3 on stream `x`, against what it read of it (`h3s_read`).
pub open spec fn h3s_read_on(v: SpecH3Server, s: Streams, x: u64) -> bool {
    rx_upto(v.h3, s, s.rx_spec(x).events.len() - rx_left(v.conn, Seq::empty(), x), x)
}

/// h3 read the streams' bytes in order, each once, and starts no stream again it let go of (while it and the connection
/// are open).
#[verifier::opaque]
pub open spec fn h3s_rx_ok(v: SpecH3Server) -> bool {
    !v.h3.v_closed() ==> (v.conn.streams.streams matches Some(s) ==> forall|x: u64| #[trigger] h3s_read_on(v, s, x))
}

/// The invariant as callers read it: over the view alone.
pub proof fn lemma_rx_view(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_rx_all(v.conn, v.h3, es, Seq::empty(), None),
        h3s_link(v.conn, es),
    ensures
        h3s_rx_ok(v),
{
    reveal(h3s_rx_all);
    reveal(h3s_rx_ok);
    let e = Seq::<SpecStreamEvent>::empty();
    if let Some(s) = v.conn.streams.streams {
        if !v.h3.v_closed() {
            assert forall|x: u64| #[trigger] h3s_read_on(v, s, x) by {
                assert(rx_one(v.conn, v.h3, es, rx_gone(v.conn, e), rx_bt(e, None, x), x));
            }
        }
    }
}

/// A connection none of whose events was read yet, and an h3 that tracks nothing.
pub proof fn lemma_rx_unread(v: SpecH3Server)
    requires
        v.conn.streams.streams matches Some(s) ==> forall|x: u64| (#[trigger] s.rx_spec(x)).events.len() == rx_left(
            v.conn,
            Seq::empty(),
            x,
        ),
        forall|x: u64| !#[trigger] h3s_tracks(v.h3, x),
        v.h3.v_highest_accepted() is None,
    ensures
        h3s_rx_ok(v),
{
    reveal(h3s_rx_ok);
    if let Some(s) = v.conn.streams.streams {
        assert forall|x: u64| #[trigger] h3s_read_on(v, s, x) by {
            assert(s.rx_spec(x).events.len() == rx_left(v.conn, Seq::empty(), x));
            assert(!h3s_tracks(v.h3, x));
            assert(s.rx_spec(x).events.take(0).len() == 0);
            lemma_empty_fine(false);
            assert(data_of(s.rx_spec(x).events.take(0)) =~= Seq::<u8>::empty());
        }
    }
}

/// What an open h3 read of request stream `x` is no error that ends the connection, unless it rejects the stream (`rx_judged`).
pub proof fn lemma_req_read(v: SpecH3Server, x: u64)
    requires
        h3s_rx_ok(v),
        !v.h3.v_closed(),
        v.conn.streams.streams is Some,
        x % 4 == 0,
    ensures
        !v_rejected_id(v.h3, x) ==> !req_bad(data_of(rx_fed(v.conn, v.conn.streams.streams->0, Seq::empty(), x)), h3s_read(v, x).1),
{
    reveal(h3s_rx_ok);
    let s = v.conn.streams.streams->0;
    assert(h3s_read_on(v, s, x));
    assert(rx_h3(v.h3, rx_fed(v.conn, s, Seq::empty(), x), x));
}

/// h3 read something of the last request it accepted.
pub proof fn lemma_highest_read(v: SpecH3Server, x: u64)
    requires
        h3s_rx_ok(v),
        !v.h3.v_closed(),
        v.conn.streams.streams is Some,
        x % 4 == 0,
        v.h3.v_highest_accepted() == Some(x),
    ensures
        h3s_read(v, x) != (0nat, false),
{
    reveal(h3s_rx_ok);
    let s = v.conn.streams.streams->0;
    assert(h3s_read_on(v, s, x));
    assert(rx_h3(v.h3, rx_fed(v.conn, s, Seq::empty(), x), x));
}

/// The first part of a prefix is a prefix.
proof fn lemma_part_of_prefix(m: Map<nat, u8>, n: nat, a: Seq<u8>, b: Seq<u8>)
    requires
        a + b == rfc_prefix(m, n),
    ensures
        a.len() <= n,
        a == rfc_prefix(m, a.len()),
{
    let p = rfc_prefix(m, n);
    assert(p.len() == n);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == rfc_prefix(m, a.len())[i] by {
        assert((a + b)[i] == a[i]);
        assert(p[i] == m[i as nat]);
    }
    assert(a =~= rfc_prefix(m, a.len()));
}

/// `x`'s bytes h3 read are the first `h3s_read(v, x).0` of those its receiving part holds, in order; a FIN read is at the
/// stream's final size. A request stream h3 reads, or whose request it handed over, holds no other bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_read_prefix(v: SpecH3Server, x: u64)
    requires
        h3s_rx_ok(v),
        !v.h3.v_closed(),
        v.conn.streams.streams is Some,
    ensures
        ({
            let r = v.conn.streams.streams->0.rx_spec(x);
            let m = rfc_received(r.ins);
            let (n, fin) = h3s_read(v, x);
            let b = rfc_prefix(m, n);
            &&& n <= rfc_contiguous(m)
            &&& fin ==> r.final_size == Some(n) && r.state is DataRead
            &&& x % 4 == 0 && v.h3.v_req_receiving(x) ==> v.h3.v_req_hist(x).0 == b
            &&& x % 4 == 0 && v.h3.v_req_known(x) && v.h3.v_req_state(x)->0.head ==> v.h3.v_req_hist(x).0.is_prefix_of(b)
            &&& x % 4 == 2 && v.h3.v_uni_known(x) ==> v.h3.v_uni_hist(x).0 == b
            &&& data_of(rx_fed(v.conn, v.conn.streams.streams->0, Seq::empty(), x)) == b
        }),
{
    reveal(h3s_rx_ok);
    let s = v.conn.streams.streams->0;
    assert(h3s_read_on(v, s, x));
    lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    let r = s.rx_spec(x);
    let h = r.events;
    let k = h.len() - rx_left(v.conn, Seq::empty(), x);
    let f = h.take(k);
    assert(f == rx_fed(v.conn, s, Seq::empty(), x));
    assert(h =~= f + h.skip(k));
    lemma_data_of_add(f, h.skip(k));
    let m = rfc_received(r.ins);
    assert(data_of(h) == rfc_prefix(m, r.delivered));
    lemma_part_of_prefix(m, r.delivered, data_of(f), data_of(h.skip(k)));
    if rx_over(f) && f.last() is Data {
        assert(recv_event_ok(h[k - 1], x, k - 1 == h.len() - 1));
        assert(k == h.len());
        assert(f =~= h);
    }
}

} // verus!
