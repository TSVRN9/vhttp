//! What HTTP/3 heard of each peer stream (`heard`) is the bytes of the stream's receive events that were handed over and taken from
//! the batch, in order: an equality, whatever h3 made of them, also in the step that closes the connection. Part of `h3s_ans::ans_ok`;
//! callers read it as `h3s_heard_ok`, over the view alone. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::conn_ended::*;
use crate::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use crate::conn::*;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::h3s_ans::{ev_bytes, heard_after};
#[cfg(verus_keep_ghost)]
use crate::h3s_g1::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_rxrun::*;
#[cfg(verus_keep_ghost)]
use crate::reassembly::*;
use crate::recv_stream::*;
use crate::streams::*;
use h3::api_spec::h3_view::SpecH3;

verus! {

/// The receive events of stream `x`.
pub open spec fn evs_of(es: Option<Streams>, x: u64) -> Seq<SpecStreamEvent> {
    match es {
        Some(s) => s.rx_spec(x).events,
        None => Seq::empty(),
    }
}

/// How many of them the connection still holds.
pub open spec fn kept_of(c: SpecConn, x: u64) -> nat {
    rx_of(event_views(c.streams.events), x).len()
}

/// Those it handed over.
pub open spec fn handed(c: SpecConn, es: Option<Streams>, x: u64) -> Seq<SpecStreamEvent> {
    evs_of(es, x).take(evs_of(es, x).len() - kept_of(c, x))
}

pub open spec fn held_fits(c: SpecConn, es: Option<Streams>, x: u64) -> bool {
    kept_of(c, x) <= evs_of(es, x).len()
}

/// The connection holds no event and will never get one.
pub open spec fn rx_none(c: SpecConn) -> bool {
    c.streams.streams is None && c.streams.events.len() == 0
}

/// `hd` is the bytes of the events of stream `x` handed over, but for those of the batch `bt`, still to feed. An ended connection may
/// have dropped the events it held (N8): then `hd` is the first of those bytes.
pub open spec fn heard_on(c: SpecConn, es: Option<Streams>, bt: Seq<SpecStreamEvent>, hd: Seq<u8>, x: u64) -> bool {
    let (e, b) = (handed(c, es, x), rx_of(bt, x).len());
    let f = data_of(e.take(e.len() - b));
    &&& held_fits(c, es, x)
    &&& b <= e.len()
    &&& if rx_none(c) && bt.len() == 0 {
        hd.is_prefix_of(f)
    } else {
        hd == f
    }
}

#[verifier::opaque]
pub open spec fn heard_all(c: SpecConn, es: Option<Streams>, bt: Seq<SpecStreamEvent>, hd: spec_fn(u64) -> Seq<u8>) -> bool {
    forall|x: u64| #[trigger] heard_on(c, es, bt, hd(x), x)
}

/// A connection step that hands over no event.
pub open spec fn handed_kept_on(c0: SpecConn, es0: Option<Streams>, c1: SpecConn, es1: Option<Streams>, x: u64) -> bool {
    held_fits(c0, es0, x) ==> held_fits(c1, es1, x) && handed(c1, es1, x) == handed(c0, es0, x) && (rx_none(c0) && !rx_none(c1) ==> handed(
        c0,
        es0,
        x,
    ).len() == 0)
}

#[verifier::opaque]
pub open spec fn handed_kept(c0: SpecConn, es0: Option<Streams>, c1: SpecConn, es1: Option<Streams>) -> bool {
    forall|x: u64| #[trigger] handed_kept_on(c0, es0, c1, es1, x)
}

pub proof fn lemma_handed_trans(c0: SpecConn, es0: Option<Streams>, c1: SpecConn, es1: Option<Streams>, c2: SpecConn, es2: Option<Streams>)
    requires
        handed_kept(c0, es0, c1, es1),
        handed_kept(c1, es1, c2, es2),
    ensures
        handed_kept(c0, es0, c2, es2),
{
    reveal(handed_kept);
    assert forall|x: u64| #[trigger] handed_kept_on(c0, es0, c2, es2, x) by {
        assert(handed_kept_on(c0, es0, c1, es1, x));
        assert(handed_kept_on(c1, es1, c2, es2, x));
    }
}

/// The streams and the events they gave stay.
pub proof fn lemma_handed_same(c0: SpecConn, es0: Option<Streams>, c1: SpecConn, es1: Option<Streams>)
    requires
        c1.streams.events == c0.streams.events,
        c1.streams.streams is None == c0.streams.streams is None,
        forall|x: u64| #[trigger] evs_of(es1, x) == evs_of(es0, x),
    ensures
        handed_kept(c0, es0, c1, es1),
{
    reveal(handed_kept);
    assert forall|x: u64| #[trigger] handed_kept_on(c0, es0, c1, es1, x) by {
        assert(evs_of(es1, x) == evs_of(es0, x));
    }
}

/// A connection op with `h3s_rx_step`: what it receives, it holds.
#[verifier::spinoff_prover]
pub proof fn lemma_handed_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
    ensures
        handed_kept(c0, es, c1, h3s_es_next(c0, c1, es)),
{
    reveal(handed_kept);
    let es1 = h3s_es_next(c0, c1, es);
    lemma_es_step(c0, c1, h, es);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v1 == v0 + n);
    assert(v0.len() == c0.streams.events.len() && v1.len() == c1.streams.events.len());
    assert forall|x: u64| #[trigger] handed_kept_on(c0, es, c1, es1, x) by {
        lemma_rx_of_add(v0, n, x);
        match (c0.streams.streams, c1.streams.streams) {
            (Some(s0), _) => {
                let s1 = es1->0;
                assert(s1.wf() && peer_rx(s0, s1, n));
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
                if held_fits(c0, es, x) {
                    assert(handed(c1, es1, x) =~= handed(c0, es, x));
                }
            },
            (None, Some(s1)) => {
                if es is Some {
                    lemma_ended_no_revival(c0, c1);
                }
                let s = choose|s: Streams| streams_fresh(s) && #[trigger] peer_rx(s, s1, n);
                assert(s.rx_spec(x).events.len() == 0);
                assert(s1.rx_spec(x).events == s.rx_spec(x).events + rx_of(n, x));
                assert(rx_of(v0, x).len() == 0);
                assert(handed(c1, es1, x) =~= handed(c0, es, x));
            },
            (None, None) => {
                assert(v1 =~= v0);
            },
        }
    }
}

pub proof fn lemma_heard_keep(
    c0: SpecConn,
    es0: Option<Streams>,
    c1: SpecConn,
    es1: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        handed_kept(c0, es0, c1, es1),
        heard_all(c0, es0, bt, hd),
    ensures
        heard_all(c1, es1, bt, hd),
{
    reveal(handed_kept);
    reveal(heard_all);
    assert forall|x: u64| #[trigger] heard_on(c1, es1, bt, hd(x), x) by {
        assert(heard_on(c0, es0, bt, hd(x), x));
        assert(handed_kept_on(c0, es0, c1, es1, x));
        let e = handed(c0, es0, x);
        if e.len() == 0 {
            assert(data_of(e.take(0)) =~= Seq::<u8>::empty());
            assert(hd(x) =~= Seq::<u8>::empty());
        }
    }
}

/// The poll hands the held events over: they are the batch.
pub proof fn lemma_heard_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        h3s_es_inv(c0, h, es),
        conn_poll_step(c0, c1),
        c1.streams.streams matches Some(s1) ==> s1.wf(),
        c1.streams.events.len() == 0,
        heard_all(c0, es, Seq::empty(), hd),
    ensures
        heard_all(c1, h3s_es_next(c0, c1, es), event_views(c0.streams.events), hd),
{
    reveal(heard_all);
    let es1 = h3s_es_next(c0, c1, es);
    let bt = event_views(c0.streams.events);
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c1.streams.events) =~= none);
    assert forall|x: u64| #[trigger] heard_on(c1, es1, bt, hd(x), x) by {
        assert(heard_on(c0, es, none, hd(x), x));
        assert(rx_of(none, x) =~= none);
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
        }
        assert(evs_of(es1, x) == evs_of(es, x));
        let (e0, e1) = (handed(c0, es, x), handed(c1, es1, x));
        assert(e1 =~= evs_of(es, x));
        assert(e1.take(e1.len() - rx_of(bt, x).len()) =~= e0);
        assert(e0.take(e0.len() as int) =~= e0);
    }
}

/// N8: an ended connection's held events dropped.
pub proof fn lemma_heard_clear(c0: SpecConn, c1: SpecConn, es: Option<Streams>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        rx_none(c1),
        heard_all(c0, es, Seq::empty(), hd),
    ensures
        heard_all(c1, es, Seq::empty(), hd),
{
    reveal(heard_all);
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c1.streams.events) =~= none);
    assert forall|x: u64| #[trigger] heard_on(c1, es, none, hd(x), x) by {
        assert(heard_on(c0, es, none, hd(x), x));
        assert(rx_of(none, x) =~= none);
        let all = evs_of(es, x);
        let (e0, e1) = (handed(c0, es, x), handed(c1, es, x));
        assert(e0.take(e0.len() as int) =~= e0);
        assert(e1.take(e1.len() as int) =~= all);
        let k = all.len() - kept_of(c0, x);
        assert(all =~= e0 + all.skip(k));
        lemma_data_of_add(e0, all.skip(k));
        assert(data_of(all).take(hd(x).len() as int) =~= hd(x));
    }
}

/// Before any stream.
pub proof fn lemma_heard_none(c: SpecConn, hd: spec_fn(u64) -> Seq<u8>)
    requires
        c.streams.events.len() == 0,
        forall|x: u64| #[trigger] hd(x) == Seq::<u8>::empty(),
    ensures
        heard_all(c, None, Seq::empty(), hd),
{
    reveal(heard_all);
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c.streams.events) =~= none);
    assert forall|x: u64| #[trigger] heard_on(c, None, none, hd(x), x) by {
        assert(rx_of(none, x) =~= none);
        assert(hd(x) == Seq::<u8>::empty());
        assert(handed(c, None, x) =~= none);
        assert(none.take(0) =~= none);
    }
}

/// The batch's first event is fed, or skipped: its bytes were heard.
#[verifier::spinoff_prover]
pub proof fn lemma_heard_next(c: SpecConn, es: Option<Streams>, rest: Seq<SpecStreamEvent>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        rest.len() > 0,
        c.streams.events.len() == 0,
        rx_event_id(rest[0]) matches Some(id) ==> es is Some && h3s_suf_one(es->0, rest, id),
        heard_all(c, es, rest, hd),
    ensures
        heard_all(c, es, rest.skip(1), heard_after(hd, rest[0])),
{
    reveal(heard_all);
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c.streams.events) =~= none);
    let hd1 = heard_after(hd, rest[0]);
    assert forall|x: u64| #[trigger] heard_on(c, es, rest.skip(1), hd1(x), x) by {
        assert(heard_on(c, es, rest, hd(x), x));
        assert(rx_of(none, x) =~= none);
        let (e, r, r1) = (handed(c, es, x), rx_of(rest, x), rx_of(rest.skip(1), x));
        assert(e =~= evs_of(es, x));
        lemma_rx_of_add(rest.take(1), rest.skip(1), x);
        assert(rest.take(1) + rest.skip(1) =~= rest);
        assert(rest.take(1).drop_last() =~= none);
        assert(rest.take(1).last() == rest[0]);
        if rx_event_id(rest[0]) == Some(x) {
            assert(rx_of(rest.take(1), x) =~= seq![rest[0]]);
            assert(r =~= seq![rest[0]] + r1);
            let k = e.len() - r.len();
            assert(e.subrange(k, e.len() as int)[0] == r[0]);
            assert(e[k] == rest[0]);
            assert(e.take(k + 1).drop_last() =~= e.take(k));
            assert(e.take(k + 1).last() == rest[0]);
            assert(hd1(x) =~= data_of(e.take(k + 1)));
        } else {
            assert(rx_of(rest.take(1), x) =~= none);
            assert(r =~= r1);
            assert(hd1(x) =~= hd(x));
        }
    }
}

// =============================================================================
// Whether HTTP/3 was fed a stream's FIN (`h3s_quits` asks of each such stream too, though it delivered no byte)
// =============================================================================

/// HTTP/3 was fed the end of stream `x` by its FIN: the last of the events handed over, but for those of the batch `bt`.
#[verifier::opaque]
pub open spec fn fin_heard(c: SpecConn, es: Option<Streams>, bt: Seq<SpecStreamEvent>, x: u64) -> bool {
    let e = handed(c, es, x);
    rx_fin(e.take(e.len() - rx_of(bt, x).len()))
}

/// A connection step that hands over no event.
pub proof fn lemma_fin_keep(
    c0: SpecConn,
    es0: Option<Streams>,
    c1: SpecConn,
    es1: Option<Streams>,
    bt: Seq<SpecStreamEvent>,
    hd: spec_fn(u64) -> Seq<u8>,
)
    requires
        handed_kept(c0, es0, c1, es1),
        heard_all(c0, es0, bt, hd),
    ensures
        forall|x: u64| #[trigger] fin_heard(c1, es1, bt, x) == fin_heard(c0, es0, bt, x),
{
    reveal(handed_kept);
    reveal(heard_all);
    assert forall|x: u64| #[trigger] fin_heard(c1, es1, bt, x) == fin_heard(c0, es0, bt, x) by {
        assert(heard_on(c0, es0, bt, hd(x), x));
        assert(handed_kept_on(c0, es0, c1, es1, x));
        reveal(fin_heard);
    }
}

/// The poll hands the held events over: what was fed stays.
pub proof fn lemma_fin_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, hd: spec_fn(u64) -> Seq<u8>)
    requires
        h3s_es_inv(c0, h, es),
        conn_poll_step(c0, c1),
        c1.streams.streams matches Some(s1) ==> s1.wf(),
        c1.streams.events.len() == 0,
        heard_all(c0, es, Seq::empty(), hd),
    ensures
        forall|x: u64| #[trigger] fin_heard(c1, h3s_es_next(c0, c1, es), event_views(c0.streams.events), x) == fin_heard(
            c0,
            es,
            Seq::empty(),
            x,
        ),
{
    reveal(heard_all);
    let es1 = h3s_es_next(c0, c1, es);
    let bt = event_views(c0.streams.events);
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c1.streams.events) =~= none);
    assert forall|x: u64| #[trigger] fin_heard(c1, es1, bt, x) == fin_heard(c0, es, none, x) by {
        reveal(fin_heard);
        assert(heard_on(c0, es, none, hd(x), x));
        assert(rx_of(none, x) =~= none);
        if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
        }
        assert(evs_of(es1, x) == evs_of(es, x));
        let (e0, e1) = (handed(c0, es, x), handed(c1, es1, x));
        assert(e1 =~= evs_of(es, x));
        assert(e1.take(e1.len() - rx_of(bt, x).len()) =~= e0);
        assert(e0.take(e0.len() as int) =~= e0);
    }
}

/// Before any event is handed over.
pub proof fn lemma_fin_none(c0: SpecConn, c1: SpecConn, es1: Option<Streams>)
    requires
        c0.streams.events.len() == 0,
        handed_kept(c0, None, c1, es1),
    ensures
        forall|x: u64| !#[trigger] fin_heard(c1, es1, Seq::empty(), x),
{
    reveal(handed_kept);
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c0.streams.events) =~= none);
    assert forall|x: u64| !#[trigger] fin_heard(c1, es1, none, x) by {
        reveal(fin_heard);
        assert(rx_of(none, x) =~= none);
        assert(handed_kept_on(c0, None, c1, es1, x));
        assert(handed(c0, None, x) =~= none);
    }
}

/// The batch loses its first event: only of that event's stream does anything change, and after a reset there is no FIN.
pub proof fn lemma_fin_next(c: SpecConn, es: Option<Streams>, rest: Seq<SpecStreamEvent>)
    requires
        rest.len() > 0,
        c.streams.events.len() == 0,
        rx_event_id(rest[0]) matches Some(id) ==> es is Some && h3s_suf_one(es->0, rest, id),
    ensures
        forall|x: u64| rx_event_id(rest[0]) != Some(x) ==> #[trigger] fin_heard(c, es, rest.skip(1), x) == fin_heard(c, es, rest, x),
        rest[0] matches SpecStreamEvent::Reset { id, .. } ==> !fin_heard(c, es, rest.skip(1), id),
{
    let none = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c.streams.events) =~= none);
    assert(rest.take(1).drop_last() =~= none);
    assert(rest.take(1).last() == rest[0]);
    assert(rest.take(1) + rest.skip(1) =~= rest);
    assert forall|x: u64| rx_event_id(rest[0]) != Some(x) implies #[trigger] fin_heard(c, es, rest.skip(1), x) == fin_heard(c, es, rest, x) by {
        reveal(fin_heard);
        lemma_rx_of_add(rest.take(1), rest.skip(1), x);
        assert(rx_of(none, x) =~= none);
        assert(rx_of(rest.take(1), x) =~= none);
        assert(rx_of(rest, x) =~= rx_of(rest.skip(1), x));
    }
    if let SpecStreamEvent::Reset { id, .. } = rest[0] {
        reveal(fin_heard);
        lemma_rx_of_add(rest.take(1), rest.skip(1), id);
        assert(rx_of(none, id) =~= none);
        assert(rx_of(rest.take(1), id) =~= seq![rest[0]]);
        assert(h3s_suf_one(es->0, rest, id));
        let (e, r, r1) = (handed(c, es, id), rx_of(rest, id), rx_of(rest.skip(1), id));
        assert(rx_of(none, id) =~= none);
        assert(e =~= evs_of(es, id));
        assert(r =~= seq![rest[0]] + r1);
        let k = e.len() - r.len();
        assert(e.subrange(k, e.len() as int)[0] == r[0]);
        assert(e[k] == rest[0]);
        assert(e.len() - r1.len() == k + 1);
        assert(e.take(k + 1).last() == rest[0]);
    }
}

// =============================================================================
// Over the view: what callers of `H3ServerApi` read
// =============================================================================

/// HTTP/3 of an open connection heard of peer stream `x` the bytes it read (`h3s_read`).
pub open spec fn heard_read(v: SpecH3Server, x: u64) -> bool {
    match v.conn.streams.streams {
        Some(s) => v.v_heard(x) == data_of(rx_fed(v.conn, s, Seq::empty(), x)),
        None => v.v_heard(x).len() == 0,
    }
}

#[verifier::opaque]
pub open spec fn h3s_heard_ok(v: SpecH3Server) -> bool {
    v.conn.v_phase_spec() is Open ==> forall|x: u64| #[trigger] heard_read(v, x)
}

/// A view that read no event and heard nothing.
pub proof fn lemma_heard_unread(v: SpecH3Server)
    requires
        v.conn.streams.streams matches Some(s) ==> forall|x: u64| (#[trigger] s.rx_spec(x)).events.len() == rx_left(v.conn, Seq::empty(), x),
        forall|x: u64| (#[trigger] v.v_heard(x)).len() == 0,
    ensures
        h3s_heard_ok(v),
{
    reveal(h3s_heard_ok);
    if let Some(s) = v.conn.streams.streams {
        assert forall|x: u64| #[trigger] heard_read(v, x) by {
            assert(s.rx_spec(x).events.len() == rx_left(v.conn, Seq::empty(), x));
            assert(rx_fed(v.conn, s, Seq::empty(), x) =~= Seq::empty());
            assert(v.v_heard(x) =~= Seq::<u8>::empty());
        }
    }
}

pub proof fn lemma_heard_view(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_link(v.conn, es),
        heard_all(v.conn, es, Seq::empty(), v.heard),
    ensures
        h3s_heard_ok(v),
{
    reveal(heard_all);
    reveal(h3s_heard_ok);
    let none = Seq::<SpecStreamEvent>::empty();
    if v.conn.v_phase_spec() is Open {
        assert forall|x: u64| #[trigger] heard_read(v, x) by {
            assert(heard_on(v.conn, es, none, (v.heard)(x), x));
            assert(rx_of(none, x) =~= none);
            let e = handed(v.conn, es, x);
            assert(e.take(e.len() as int) =~= e);
            if es is None {
                assert(e =~= none);
            }
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# Endpoints MUST be able to deliver stream data to an application as an
//# ordered byte stream.
/// `h3s_rxrun::lemma_run_read` of the bytes HTTP/3 heard: they are the first `n` that the STREAM frames taken carry, `n` being
/// what it read.
pub proof fn lemma_run_heard(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        crate::api_spec::conn_rx::conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_rx_ok(v),
        h3s_heard_ok(v),
        !v.h3.v_closed(),
    ensures
        v.v_heard(x) == rfc_prefix(rfc_received(chunks_in(fs, x)), h3s_read(v, x).0),
{
    reveal(h3s_heard_ok);
    assert(heard_read(v, x));
    let m = rfc_received(chunks_in(fs, x));
    if let Some(s) = v.conn.streams.streams {
        lemma_read_prefix(v, x);
        assert(crate::api_spec::conn_rx::rx_run_one(c0, v.conn, fs, x)) by {
            reveal(crate::api_spec::conn_rx::conn_rx_run);
        }
        crate::api_spec::conn_rx::lemma_fresh_part(x);
        let r = crate::api_spec::conn_rx::conn_rx(v.conn, x);
        let all = chunks_in(fs, x);
        assert(crate::api_spec::conn_rx::conn_rx(c0, x).ins + all =~= all);
        lemma_prefix_later(r.ins, all, h3s_read(v, x).0);
    } else {
        assert(rfc_prefix(m, 0) =~= Seq::<u8>::empty());
        assert(v.v_heard(x) =~= Seq::<u8>::empty());
    }
}

} // verus!
