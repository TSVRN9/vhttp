//! The streams that carry no response (`h3s_own_at`), across the glue's calls: our control stream holds exactly what h3 says
//! it wrote there, which is our SETTINGS and then GOAWAY frames only (RFC 9114 §6.2.1, `h3::api::h3_ctrl_ok`), and the server
//! writes on no other stream but the requests'. The glue's relations say what each call emitted, so this is a proof over them.
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use crate::h3_server_api::{h3s_fresh, SendError};
#[cfg(verus_keep_ghost)]
use crate::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::event_views;
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::h3_step_start;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::conn::{added, one_response_f, outs_view, writes_on, Output};
use h3::conn::SpecOutput;
#[cfg(verus_keep_ghost)]
use h3::message::SpecResponse;

verus! {

/// Writes on request streams and our control stream only leave the others empty.
proof fn lemma_own_writes(o: Seq<SpecOutput>, x: u64)
    requires
        h3s_own_writes(o),
        x % 4 != 0 && x != 3,
    ensures
        writes_on(o, x) == Seq::<u8>::empty(),
    decreases o.len(),
{
    if o.len() > 0 {
        let d = o.drop_last();
        assert forall|i: int| 0 <= i < d.len() && (#[trigger] d[i]) is StreamWrite implies d[i]->StreamWrite_stream_id % 4 == 0
            || d[i]->StreamWrite_stream_id == 3 by {
            assert(d[i] == o[i]);
        }
        lemma_own_writes(d, x);
        assert(o.last() == o[o.len() - 1]);
        assert(writes_on(o, x) =~= Seq::<u8>::empty());
    }
}

/// One call of h3's: its control bytes and what was emitted on stream 3 grow alike.
proof fn lemma_own_call(h0: SpecH3, m0: spec_fn(u64) -> Seq<u8>, a: Seq<SpecOutput>, h1: SpecH3, m1: spec_fn(u64) -> Seq<u8>)
    requires
        h3s_own_at(h0, m0),
        h3s_own_writes(a),
        h1.v_ctrl_bytes() == h0.v_ctrl_bytes() + writes_on(a, 3),
        h3s_em_step(m0, a, m1),
    ensures
        h3s_own_at(h1, m1),
{
    reveal(h3s_own_at);
    assert(m1(3) == m0(3) + writes_on(a, 3));
    assert forall|x: u64| x % 4 != 0 && x != 3 implies (#[trigger] m1(x)).len() == 0 by {
        lemma_own_writes(a, x);
        assert(m1(x) == m0(x) + writes_on(a, x));
    }
}

/// Nothing emitted and our control stream as it was.
pub proof fn lemma_own_same(o: SpecH3Server, n: SpecH3Server)
    requires
        n.started == o.started,
        n.h3.v_ctrl_bytes() == o.h3.v_ctrl_bytes(),
        forall|j: u64| #[trigger] n.v_emitted(j) == o.v_emitted(j),
    ensures
        h3s_own_kept(o, n),
{
    reveal(h3s_own_at);
    assert(n.v_emitted(3) == o.v_emitted(3));
    assert forall|x: u64| h3s_own_at(o.h3, o.emitted) && x % 4 != 0 && x != 3 implies (#[trigger] (n.emitted)(x)).len() == 0 by {
        assert(n.v_emitted(x) == o.v_emitted(x));
        assert((o.emitted)(x).len() == 0);
    }
}

/// h3 fed any events.
proof fn lemma_own_fed(h0: SpecH3, m0: spec_fn(u64) -> Seq<u8>, evs: Seq<SpecStreamEvent>, h1: SpecH3, m1: spec_fn(u64) -> Seq<u8>)
    requires
        h3s_fed_em(h0, m0, evs, h1, m1),
        h3s_own_at(h0, m0),
    ensures
        h3s_own_at(h1, m1),
        h1.v_ctrl_bytes().len() >= h0.v_ctrl_bytes().len(),
    decreases evs.len(),
{
    reveal(h3s_fed_em);
    if evs.len() == 0 {
        reveal(h3s_own_at);
        assert(m1(3) == m0(3));
    } else {
        let (hm, mm, o0, o1) = choose|hm: SpecH3, mm: spec_fn(u64) -> Seq<u8>, o0: Seq<Output>, o1: Seq<Output>| #[trigger]
            v_one_call(hm, h1, evs.last(), o0, o1) && #[trigger] h3s_em_step(mm, added(o0, o1), m1) && h3s_fed_em(
                h0,
                m0,
                evs.drop_last(),
                hm,
                mm,
            );
        lemma_own_fed(h0, m0, evs.drop_last(), hm, mm);
        lemma_own_call(hm, mm, added(o0, o1), h1, m1);
    }
}

/// h3 fed any events sends no GOAWAY.
proof fn lemma_fed_goaways(h0: SpecH3, m0: spec_fn(u64) -> Seq<u8>, evs: Seq<SpecStreamEvent>, h1: SpecH3, m1: spec_fn(u64) -> Seq<u8>)
    requires
        h3s_fed_em(h0, m0, evs, h1, m1),
    ensures
        h1.v_goaways() == h0.v_goaways(),
    decreases evs.len(),
{
    reveal(h3s_fed_em);
    if evs.len() > 0 {
        let (hm, mm, o0, o1) = choose|hm: SpecH3, mm: spec_fn(u64) -> Seq<u8>, o0: Seq<Output>, o1: Seq<Output>| #[trigger]
            v_one_call(hm, h1, evs.last(), o0, o1) && #[trigger] h3s_em_step(mm, added(o0, o1), m1) && h3s_fed_em(
                h0,
                m0,
                evs.drop_last(),
                hm,
                mm,
            );
        lemma_fed_goaways(h0, m0, evs.drop_last(), hm, mm);
    }
}

proof fn lemma_pump_goaways(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        n.h3.v_goaways() == o.h3.v_goaways(),
{
    reveal(h3s_step_pump);
    reveal(h3s_pump_emits);
    let evs = event_views(o.v_conn_spec().v_events_spec());
    if o.v_started_spec() {
        lemma_fed_goaways(o.h3, o.emitted, evs, n.h3, n.emitted);
    } else if n.v_started_spec() {
        let (hs, ms, w) = choose|hs: SpecH3, ms: spec_fn(u64) -> Seq<u8>, w: Seq<Output>| #[trigger]
            h3_step_start(o.h3, hs, Seq::empty(), w) && #[trigger] h3s_em_step(o.emitted, outs_view(w), ms) && h3s_fed_em(
                hs,
                ms,
                evs,
                n.h3,
                n.emitted,
            );
        lemma_fed_goaways(hs, ms, evs, n.h3, n.emitted);
    }
}

/// `pump`, which sends no GOAWAY.
pub proof fn lemma_own_pump(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        h3s_own_kept(o, n),
        n.h3.v_goaways() == o.h3.v_goaways(),
{
    lemma_pump_goaways(o, n, a0, a1);
    reveal(h3s_step_pump);
    reveal(h3s_pump_emits);
    let evs = event_views(o.v_conn_spec().v_events_spec());
    if !n.v_started_spec() {
        lemma_own_same(o, n);
    } else if h3s_own_ok(o) {
        if o.v_started_spec() {
            lemma_own_fed(o.h3, o.emitted, evs, n.h3, n.emitted);
        } else {
            let (hs, ms, w) = choose|hs: SpecH3, ms: spec_fn(u64) -> Seq<u8>, w: Seq<Output>| #[trigger]
                h3_step_start(o.h3, hs, Seq::empty(), w) && #[trigger] h3s_em_step(o.emitted, outs_view(w), ms) && h3s_fed_em(
                    hs,
                    ms,
                    evs,
                    n.h3,
                    n.emitted,
                );
            h3::api_spec::h3_codes::lemma_added_empty(w);
            lemma_own_call(o.h3, o.emitted, outs_view(w), hs, ms);
            lemma_own_fed(hs, ms, evs, n.h3, n.emitted);
            lemma_own_started(o, n);
        }
    }
}

/// A pump that starts h3 leaves our SETTINGS written.
proof fn lemma_own_started(o: SpecH3Server, n: SpecH3Server)
    requires
        exists|hs: SpecH3|
            #[trigger] hs.v_ctrl_bytes() == h3::conn::ctrl_preamble() && v_fed(
                hs,
                event_views(o.v_conn_spec().v_events_spec()),
                n.v_h3_spec(),
            ),
    ensures
        n.h3.v_ctrl_bytes().len() > 0,
{
    let evs = event_views(o.v_conn_spec().v_events_spec());
    let hs = choose|hs: SpecH3| #[trigger] hs.v_ctrl_bytes() == h3::conn::ctrl_preamble() && v_fed(hs, evs, n.v_h3_spec());
    lemma_fed_ctrl(hs, evs, n.h3);
}

/// h3 fed any events takes nothing off our control stream.
proof fn lemma_fed_ctrl(h0: SpecH3, evs: Seq<SpecStreamEvent>, h1: SpecH3)
    requires
        v_fed(h0, evs, h1),
    ensures
        h1.v_ctrl_bytes().len() >= h0.v_ctrl_bytes().len(),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let (hm, o0, o1) = choose|hm: SpecH3, o0: Seq<Output>, o1: Seq<Output>| #[trigger]
            v_one_call(hm, h1, evs.last(), o0, o1) && v_fed(h0, evs.drop_last(), hm);
        lemma_fed_ctrl(h0, evs.drop_last(), hm);
    }
}

/// `send_response`.
pub proof fn lemma_own_respond(
    o: SpecH3Server,
    n: SpecH3Server,
    id: u64,
    resp: SpecResponse,
    fin: bool,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
    r: Result<(), SendError>,
)
    requires
        h3s_step_send_response(o, n, id, resp, fin, a0, a1, r),
    ensures
        h3s_own_kept(o, n),
        n.h3.v_goaways() == o.h3.v_goaways(),
{
    reveal(h3s_step_send_response);
    if r is Ok {
        let a = choose|a: Seq<SpecOutput>| #[trigger] one_response_f(a, id, resp, fin) && forall|j: u64| #[trigger]
            n.v_emitted(j) == o.v_emitted(j) + writes_on(a, j);
        assert forall|j: u64| j % 4 != 0 implies #[trigger] n.v_emitted(j) == o.v_emitted(j) by {
            assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
            reveal_with_fuel(writes_on, 2);
            assert(a.last() == a[0]);
            assert(n.v_emitted(j) == o.v_emitted(j) + writes_on(a, j));
            assert(n.v_emitted(j) =~= o.v_emitted(j));
        }
        reveal(h3s_own_at);
        assert(n.v_emitted(3) == o.v_emitted(3));
        assert forall|x: u64| h3s_own_at(o.h3, o.emitted) && x % 4 != 0 && x != 3 implies (#[trigger] (n.emitted)(x)).len()
            == 0 by {
            assert(n.v_emitted(x) == o.v_emitted(x));
            assert((o.emitted)(x).len() == 0);
        }
    } else {
        lemma_own_same(o, n);
    }
}

/// A fresh glue has emitted nothing.
pub proof fn lemma_own_fresh(v: SpecH3Server)
    requires
        h3s_fresh(v),
    ensures
        h3s_own_ok(v),
{
    reveal(h3s_own_at);
    assert(v.v_emitted(3) == Seq::<u8>::empty());
    assert forall|x: u64| (#[trigger] (v.emitted)(x)).len() == 0 by {
        assert(v.v_emitted(x) == Seq::<u8>::empty());
    }
}

} // verus!
