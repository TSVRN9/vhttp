//! H3-4 (G1): `H3Api::on_stream_data`'s stream-count requires from `ConnApi`'s ensures, by
//! pigeonhole and without a runtime check (L-H3S-1). Ruling H34-R1 makes the transport hold a peer stream's slot until
//! the glue releases it (`conn_peer_inv`: removed ==> released), and the glue releases a stream only once h3 no longer
//! tracks it, so h3's table lies in the room the transport admits at every call. A stream h3 starts on is in the room
//! too (its event was appended while it was, and it is unreleased), so it is the room's one slot the table does not
//! already hold.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::{pend_live, SpecPending};
#[cfg(verus_keep_ghost)]
use crate::h3s_why::{h3s_why, lemma_outs_kept_step, lemma_why_step, outs_kept, reset_at, stop_at};
#[cfg(verus_keep_ghost)]
use crate::h3s_resets::{lemma_resets_log, lemma_resets_step, log_said, resets_ok};
#[cfg(verus_keep_ghost)]
use crate::streams::Streams;
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::conn::{conn_poll_step, conn_release_step, conn_no_revival, conn_peer_inv, conn_peer_step, conn_peer_step_by, streams_fresh};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_ended::{conn_ended, lemma_ended_by_close, lemma_ended_no_revival};
#[cfg(verus_keep_ghost)]
use crate::streams::{poll_steps, rx_same_but_take, release_step, ev_appended, ev_pushed, peer_limits_kept, peer_rx, peer_step, peer_step_by, rx_event_id, rx_of, push_ok, stop_in};
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{event_views, recv_events_ok, ends_stream};
#[cfg(verus_keep_ghost)]
use h3::api::h3_inv;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_hist_by, conn_hist_sent, conn_hist_step};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::{conn_tx_kept, lemma_tx_kept_of};
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::limits::{H3_MAX_PEER_STREAMS, H3_MAX_PEER_UNI};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::v_frame;

verus! {

/// h3's table lies in the room of the streams `s` (the connection's current streams, or the last state they had):
/// every request stream h3 tracks is a peer bidirectional stream `s` still holds, and every peer uni stream h3 tracks a
/// peer uni stream it still holds.
pub open spec fn h3s_in_room(s: Streams, h: SpecH3) -> bool {
    &&& forall|x: u64| #[trigger] h.v_req_known(x) ==> s.peer_room(true).contains(x)
    &&& forall|x: u64| #[trigger] h.v_uni_known(x) ==> s.peer_room(false).contains(x)
}

/// G1, as `H3Api::on_stream_data` states it: a request stream the streams hold that h3 does not track yet fits under
/// `H3_MAX_PEER_STREAMS` (a uni stream under `H3_MAX_PEER_UNI`).
pub proof fn lemma_g1_pigeonhole(s: Streams, h: SpecH3, x: u64)
    requires
        s.wf(),
        h3s_in_room(s, h),
        x % 4 == 0 ==> s.peer_room(true).contains(x),
        x % 4 == 2 ==> s.peer_room(false).contains(x),
    ensures
        x % 4 == 0 && !h.v_req_known(x) ==> h.v_req_count() < H3_MAX_PEER_STREAMS,
        x % 4 == 2 && !h.v_uni_known(x) ==> h.v_uni_count() < H3_MAX_PEER_UNI,
{
    s.lemma_peer_room();
    crate::h3_server_compose::lemma_h3_peer_streams();
    if x % 4 == 0 && !h.v_req_known(x) {
        let room = s.peer_room(true);
        assert(h.rstate.dom().subset_of(room.remove(x))) by {
            assert forall|y: u64| #[trigger] h.rstate.dom().contains(y) implies room.remove(x).contains(y) by {
                assert(h.v_req_known(y));
                assert(y != x);
            }
        }
        vstd::set_lib::lemma_len_subset(h.rstate.dom(), room.remove(x));
        assert(room.remove(x).len() == room.len() - 1);
    }
    if x % 4 == 2 && !h.v_uni_known(x) {
        let room = s.peer_room(false);
        assert(h.uset.subset_of(room.remove(x))) by {
            assert forall|y: u64| #[trigger] h.uset.contains(y) implies room.remove(x).contains(y) by {
                assert(h.v_uni_known(y));
                assert(y != x);
            }
        }
        vstd::set_lib::lemma_len_subset(h.uset, room.remove(x));
        assert(room.remove(x).len() == room.len() - 1);
    }
}

/// h3 tracks stream `x` (a request stream or a peer uni stream).
pub open spec fn h3s_tracks(h: SpecH3, x: u64) -> bool {
    h.v_req_known(x) || h.v_uni_known(x)
}

/// h3 tracks nothing.
pub open spec fn h3s_tracks_none(h: SpecH3) -> bool {
    forall|x: u64| !#[trigger] h3s_tracks(h, x)
}

/// The glue's G1 invariant (rulings H34-R1, H34F-R5): every stream h3 tracks is unreleased and under the peer limit of
/// `es`, the streams' last state (`None`: the connection never had streams, so h3 tracks nothing). Unreleased means the
/// transport still holds the stream (`conn_peer_inv`).
pub open spec fn h3s_g1(h: SpecH3, es: Option<Streams>) -> bool {
    ||| h.v_closed()
    ||| h3s_g1_core(h, es)
}

/// `h3s_g1` while h3 is open (a closed h3 takes no call, so its table is not read).
pub open spec fn h3s_g1_core(h: SpecH3, es: Option<Streams>) -> bool {
    match es {
        Some(s) => forall|x: u64|
            #[trigger] h3s_tracks(h, x) ==> !s.is_released(x) && x / 4 < s.peer_limit(x % 4 == 0),
        None => h3s_tracks_none(h),
    }
}

/// The invariant gives `h3s_in_room` (an unreleased stream is not removed, and h3's keys have the right residues).
pub proof fn lemma_g1_room(s: Streams, h: SpecH3)
    requires
        h3s_g1_core(h, Some(s)),
        s.wf(),
        h3_inv(h),
    ensures
        h3s_in_room(s, h),
{
    s.lemma_peer_room();
    s.lemma_removed_released();
    assert forall|x: u64| #[trigger] h.v_req_known(x) implies s.peer_room(true).contains(x) by {
        assert(h3s_tracks(h, x));
        assert(x % 4 == 0);
    }
    assert forall|x: u64| #[trigger] h.v_uni_known(x) implies s.peer_room(false).contains(x) by {
        assert(h3s_tracks(h, x));
        assert(x % 4 == 2);
    }
}

/// A released stream's receiving part is terminal: the glue releases a stream only after its terminal event.
pub open spec fn h3s_rel(s: Streams) -> bool {
    forall|x: u64| #[trigger] s.is_released(x) ==> s.rx_ended(x)
}

/// One event the transport holds for h3 names an unreleased stream under the peer limit.
pub open spec fn h3s_held_one(s: Streams, e: SpecStreamEvent) -> bool {
    match rx_event_id(e) {
        Some(x) => !s.is_released(x) && x / 4 < s.peer_limit(x % 4 == 0) && (x % 4 == 0 || x % 4 == 2),
        None => true,
    }
}

/// The events held (in `v`) name unreleased streams under the peer limit: the glue feeds them, and the stream is in
/// the room then (so the pigeonhole applies).
pub open spec fn h3s_held(s: Streams, v: Seq<SpecStreamEvent>) -> bool {
    forall|k: int| 0 <= k < v.len() ==> #[trigger] h3s_held_one(s, v[k])
}

/// Stream `x`'s held events are a suffix of its receive history.
pub open spec fn h3s_suf_one(s: Streams, v: Seq<SpecStreamEvent>, x: u64) -> bool {
    let r = rx_of(v, x);
    let h = s.rx_spec(x).events;
    r.len() <= h.len() && h.subrange(h.len() - r.len(), h.len() as int) == r
}

pub open spec fn h3s_suf(s: Streams, v: Seq<SpecStreamEvent>) -> bool {
    forall|x: u64| #[trigger] h3s_suf_one(s, v, x)
}

/// The glue's ghost streams `es` and how it ties to the connection: the current streams when there are some, else the
/// state they ended in (`conn_ended`), else (never any) nothing and no held event.
pub open spec fn h3s_link(c: SpecConn, es: Option<Streams>) -> bool {
    &&& c.streams.streams is Some ==> es == c.streams.streams
    &&& es is None ==> c.streams.streams is None && c.streams.events.len() == 0
    &&& es is Some && c.streams.streams is None ==> conn_ended(c)
    &&& es matches Some(s) ==> s.wf()
}

/// The peer allows us our control stream (`h3s_start_gate`), so writing on it is never refused but after a reset.
pub open spec fn ctrl_ready(es: Option<Streams>) -> bool {
    es is Some && es->0.ids_spec().local_uni_limit_spec() > 0
}

pub open spec fn h3s_held_ok(c: SpecConn, es: Option<Streams>) -> bool {
    match es {
        Some(s) => h3s_held(s, event_views(c.streams.events)),
        None => true,
    }
}

pub open spec fn h3s_es_inv(c: SpecConn, h: SpecH3, es: Option<Streams>) -> bool {
    &&& h3s_link(c, es)
    &&& h3s_g1(h, es)
    &&& es matches Some(s) ==> h3s_rel(s) && h3s_suf(s, event_views(c.streams.events))
    &&& h3s_held_ok(c, es)
}

/// An event for `x` in `n` makes `x`'s events in `n` non-empty.
pub proof fn lemma_rx_of_nonempty(n: Seq<SpecStreamEvent>, k: int, x: u64)
    requires
        0 <= k < n.len(),
        rx_event_id(n[k]) == Some(x),
    ensures
        rx_of(n, x).len() > 0,
    decreases n.len(),
{
    if k < n.len() - 1 {
        lemma_rx_of_nonempty(n.drop_last(), k, x);
    }
}

pub proof fn lemma_rx_of_add(a: Seq<SpecStreamEvent>, b: Seq<SpecStreamEvent>, x: u64)
    ensures
        rx_of(a + b, x) == rx_of(a, x) + rx_of(b, x),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rx_of(b, x) =~= Seq::<SpecStreamEvent>::empty());
        assert(rx_of(a, x) + rx_of(b, x) =~= rx_of(a, x));
    } else {
        lemma_rx_of_add(a, b.drop_last(), x);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let t = if rx_event_id(b.last()) == Some(x) {
            seq![b.last()]
        } else {
            Seq::<SpecStreamEvent>::empty()
        };
        assert(rx_of(a + b, x) == rx_of(a + b.drop_last(), x) + t);
        assert(rx_of(b, x) == rx_of(b.drop_last(), x) + t);
        assert(rx_of(a, x) + (rx_of(b.drop_last(), x) + t) =~= (rx_of(a, x) + rx_of(b.drop_last(), x)) + t);
    }
}

/// A terminal receive history takes no more events.
pub proof fn lemma_terminal_final(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>, x: u64)
    requires
        s0.wf(),
        s1.wf(),
        s0.rx_ended(x),
        s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x),
    ensures
        rx_of(n, x).len() == 0,
{
    s0.lemma_rx_history();
    s1.lemma_rx_history();
    let h = s0.rx_spec(x).events;
    let t = rx_of(n, x);
    assert(recv_events_ok(s0.rx_spec(x).events, x) && recv_events_ok(s1.rx_spec(x).events, x));
    if t.len() > 0 {
        assert(h.len() > 0 && ends_stream(h.last()));
        let all = s1.rx_spec(x).events;
        assert(recv_events_ok(all, x));
        let i = h.len() - 1;
        assert(all[i] == h.last());
        assert(i != all.len() - 1);
        assert(false);
    }
}

/// One `peer_rx` step of streams that appended `n` to the held events `v0` keeps `h3s_rel`, `h3s_held` and `h3s_suf`:
/// the released set is kept, a terminal history takes no more events, and so no new event names a released stream.
proof fn lemma_held_core(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>, v0: Seq<SpecStreamEvent>, v1: Seq<SpecStreamEvent>)
    requires
        s0.wf(),
        s1.wf(),
        peer_rx(s0, s1, n),
        v1 == v0 + n,
        h3s_rel(s0),
        h3s_held(s0, v0),
        h3s_suf(s0, v0),
    ensures
        h3s_rel(s1),
        h3s_held(s1, v1),
        h3s_suf(s1, v1),
{
    s0.lemma_rx_history();
    s1.lemma_rx_history();
    assert forall|x: u64| #[trigger] s1.is_released(x) implies s1.rx_ended(x) by {
        assert(s0.is_released(x));
        assert(s0.rx_ended(x));
        lemma_terminal_final(s0, s1, n, x);
        assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
        assert(recv_events_ok(s0.rx_spec(x).events, x) && recv_events_ok(s1.rx_spec(x).events, x));
    }
    assert forall|k: int| 0 <= k < v1.len() implies #[trigger] h3s_held_one(s1, v1[k]) by {
        if let Some(x) = rx_event_id(v1[k]) {
            if k < v0.len() {
                assert(v1[k] == v0[k]);
                assert(h3s_held_one(s0, v0[k]));
                assert(s1.peer_limit(x % 4 == 0) >= s0.peer_limit(x % 4 == 0));
            } else {
                let j = k - v0.len();
                assert(v1[k] == n[j]);
                assert(push_ok(s0, n[j]));
                assert(s1.peer_limit(x % 4 == 0) >= s0.peer_limit(x % 4 == 0));
                lemma_rx_of_nonempty(n, j, x);
                if s1.is_released(x) {
                    assert(s0.is_released(x));
                    assert(s0.rx_ended(x));
                    lemma_terminal_final(s0, s1, n, x);
                }
            }
        }
    }
    assert forall|x: u64| #[trigger] h3s_suf_one(s1, v1, x) by {
        lemma_rx_of_add(v0, n, x);
        let r0 = rx_of(v0, x);
        let t = rx_of(n, x);
        let h0 = s0.rx_spec(x).events;
        let h1 = h0 + t;
        assert(s1.rx_spec(x).events == h1);
        assert(h3s_suf_one(s0, v0, x));
        let a = h0.len() - r0.len();
        assert(h1.subrange(h1.len() - (r0 + t).len(), h1.len() as int) =~= r0 + t) by {
            assert forall|i: int| 0 <= i < (r0 + t).len() implies h1.subrange(h1.len() - (r0 + t).len(), h1.len() as int)[i]
                == (r0 + t)[i] by {
                if i < r0.len() {
                    assert(h0.subrange(a, h0.len() as int)[i] == r0[i]);
                }
            }
        }
    }
}

/// What `conn_peer_step` and `conn_peer_step_by` both give (`peer_step` and `peer_step_by` are `peer_rx` and a send
/// side, of which the glue reads `resets_on`).
pub open spec fn h3s_rx_step(c0: SpecConn, c1: SpecConn) -> bool {
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    &&& ev_appended(c0.streams.events, c1.streams.events)
    &&& conn_no_revival(c0, c1)
    &&& match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => peer_rx(s0, s1, n),
        (Some(s0), None) => exists|s1: Streams| s1.wf() && #[trigger] peer_rx(s0, s1, n),
        (None, Some(s1)) => exists|s: Streams| streams_fresh(s) && #[trigger] peer_rx(s, s1, n),
        (None, None) => n.len() == 0,
    }
    // RFC 9000 §3.5: our control stream is reset for the client's STOP_SENDING alone, whose event was pushed.
    &&& c1.streams.streams matches Some(s1) ==> (s1.send_reset(3) ==> stop_in(n, 3) || (c0.streams.streams matches Some(s0) && s0.send_reset(3)))
    // No request stream is left silent (`crate::h3s_quits`): a sending part reset or ended stays so.
    &&& crate::h3s_quits::resets_on(c0, c1)
}

pub proof fn lemma_rx_step_of(c0: SpecConn, c1: SpecConn)
    requires
        conn_peer_step(c0, c1),
    ensures
        h3s_rx_step(c0, c1),
        // What waits in the queue is still worth its place (`crate::h3s_live`).
        crate::h3s_live::resets_new(c0, c1, None),
        forall|p: Seq<SpecPending>| pend_live(c0, p) ==> #[trigger] pend_live(c1, p),
        // Master clause A: an op that writes nothing keeps the bytes written.
        (exists|src: ISet<SpecFrame>, out: ISet<SpecFrame>| #[trigger] conn_hist_sent(c0, c1, src, None, out)) ==> conn_tx_kept(c0, c1),
        resets_ok(c0) && conn_peer_inv(c1) && c1.v_out_log() == c0.v_out_log() && (exists|src: ISet<SpecFrame>| #[trigger] conn_hist_step(c0, c1, src, None)) ==> resets_ok(c1),
        resets_ok(c0) && conn_peer_inv(c1) && log_said(c0, c1) ==> resets_ok(c1),
        // Why each stream was reset or stopped (`crate::h3s_why`): none is here.
        conn_peer_inv(c1) && (exists|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>| #[trigger] conn_hist_sent(c0, c1, src, w, out))
            ==> forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) ==> #[trigger] h3s_why(c1, gs),
        conn_peer_inv(c1) && (c0.streams.streams is Some || conn_ended(c0)) ==> outs_kept(c0, c1),
{
    if exists|src: ISet<SpecFrame>, out: ISet<SpecFrame>| #[trigger] conn_hist_sent(c0, c1, src, None, out) {
        let (src, out) = choose|src: ISet<SpecFrame>, out: ISet<SpecFrame>| #[trigger] conn_hist_sent(c0, c1, src, None, out);
        lemma_tx_kept_of(c0, c1, src, None, out);
    }
    if resets_ok(c0) && conn_peer_inv(c1) && c1.v_out_log() == c0.v_out_log() && exists|src: ISet<SpecFrame>| #[trigger] conn_hist_step(c0, c1, src, None) {
        let src = choose|src: ISet<SpecFrame>| #[trigger] conn_hist_step(c0, c1, src, None);
        lemma_resets_step(c0, c1, src, None, None);
    }
    if resets_ok(c0) && conn_peer_inv(c1) && log_said(c0, c1) {
        lemma_resets_log(c0, c1);
    }
    reveal(peer_step);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), None) => {
            let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n);
            assert(s1.wf() && peer_rx(s0, s1, n));
            crate::h3s_quits::lemma_resets_on(c0, c1, s0, s1, None, None);
            crate::h3s_live::lemma_resets_new(c0, c1, s0, s1, None, None);
        },
        (None, Some(s1)) => {
            let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n);
            assert(streams_fresh(s) && peer_rx(s, s1, n));
            assert(!s.send_ended(3));
            crate::h3s_quits::lemma_resets_on(c0, c1, s, s1, None, None);
            crate::h3s_live::lemma_resets_new(c0, c1, s, s1, None, None);
        },
        (Some(s0), Some(s1)) => {
            crate::h3s_quits::lemma_resets_on(c0, c1, s0, s1, None, None);
            crate::h3s_live::lemma_resets_new(c0, c1, s0, s1, None, None);
        },
        (None, None) => {
            reveal(crate::h3s_quits::resets_on);
            reveal(crate::h3s_live::resets_new);
        },
    }
    assert(h3s_rx_step(c0, c1));
    assert forall|p: Seq<SpecPending>| pend_live(c0, p) implies #[trigger] pend_live(c1, p) by {
        crate::h3s_live::lemma_live_same(c0, c1, p);
    }
    if conn_peer_inv(c1) && exists|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>| #[trigger] conn_hist_sent(c0, c1, src, w, out) {
        assert forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) implies #[trigger] h3s_why(c1, gs) by {
            lemma_why_step(c0, c1, gs, None, None);
        }
    }
    if conn_peer_inv(c1) && (c0.streams.streams is Some || conn_ended(c0)) {
        lemma_outs_kept_step(c0, c1);
    }
}

/// `lemma_rx_step_of` of `stream_stop_sending`, which may stop reading stream `id`, and then with a reason.
pub proof fn lemma_rx_step_of_stop(c0: SpecConn, c1: SpecConn, id: u64)
    requires
        conn_peer_step(c0, c1),
        conn_hist_by(c0, c1, ISet::empty(), None, ISet::empty(), Some(id)),
    ensures
        h3s_rx_step(c0, c1),
        // What waits in the queue is still worth its place (`crate::h3s_live`).
        crate::h3s_live::resets_new(c0, c1, None),
        forall|p: Seq<SpecPending>| pend_live(c0, p) ==> #[trigger] pend_live(c1, p),
        conn_tx_kept(c0, c1),
        resets_ok(c0) && conn_peer_inv(c1) && c1.v_out_log() == c0.v_out_log() ==> resets_ok(c1),
        conn_peer_inv(c1) ==> forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) && stop_at(c1, gs, id) ==> #[trigger] h3s_why(c1, gs),
        conn_peer_inv(c1) && (c0.streams.streams is Some || conn_ended(c0)) ==> outs_kept(c0, c1),
{
    lemma_rx_step_of(c0, c1);
    lemma_tx_kept_of(c0, c1, ISet::empty(), None, ISet::empty());
    if resets_ok(c0) && conn_peer_inv(c1) && c1.v_out_log() == c0.v_out_log() {
        lemma_resets_step(c0, c1, ISet::empty(), None, Some(id));
    }
    if conn_peer_inv(c1) {
        reveal(peer_step);
        assert forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) && stop_at(c1, gs, id) implies #[trigger] h3s_why(c1, gs) by {
            lemma_why_step(c0, c1, gs, None, Some(id));
        }
    }
}

pub proof fn lemma_rx_step_of_by(c0: SpecConn, c1: SpecConn, fin: Option<u64>, rst: Option<u64>)
    requires
        conn_peer_step_by(c0, c1, fin, rst),
        rst != Some(3u64),
    ensures
        h3s_rx_step(c0, c1),
        // What waits in the queue is still worth its place (`crate::h3s_live`).
        crate::h3s_live::resets_new(c0, c1, rst),
        fin is None && (exists|src: ISet<SpecFrame>| #[trigger] conn_hist_step(c0, c1, src, None)) ==> conn_tx_kept(c0, c1),
        resets_ok(c0) && conn_peer_inv(c1) && c1.v_out_log() == c0.v_out_log() && (exists|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>| #[trigger] conn_hist_step(c0, c1, src, w)) ==> resets_ok(c1),
        // `crate::h3s_why`: only `rst` may be reset here, and then with a reason.
        conn_peer_inv(c1) && (exists|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>| #[trigger] conn_hist_sent(c0, c1, src, w, out))
            ==> forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) && (rst matches Some(id) ==> reset_at(c1, gs, id)) ==> #[trigger] h3s_why(c1, gs),
        conn_peer_inv(c1) && (c0.streams.streams is Some || conn_ended(c0)) ==> outs_kept(c0, c1),
{
    if resets_ok(c0) && conn_peer_inv(c1) && c1.v_out_log() == c0.v_out_log() && exists|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>| #[trigger] conn_hist_step(c0, c1, src, w) {
        let (src, w) = choose|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>| #[trigger] conn_hist_step(c0, c1, src, w);
        lemma_resets_step(c0, c1, src, w, None);
    }
    if fin is None && exists|src: ISet<SpecFrame>| #[trigger] conn_hist_step(c0, c1, src, None) {
        let src = choose|src: ISet<SpecFrame>| #[trigger] conn_hist_step(c0, c1, src, None);
        lemma_tx_kept_of(c0, c1, src, rst, ISet::empty());
    }
    reveal(peer_step_by);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), None) => {
            let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step_by(s0, s1, n, fin, rst);
            assert(s1.wf() && peer_rx(s0, s1, n));
            crate::h3s_quits::lemma_resets_on(c0, c1, s0, s1, fin, rst);
            crate::h3s_live::lemma_resets_new(c0, c1, s0, s1, fin, rst);
        },
        (None, Some(s1)) => {
            let s = choose|s: Streams|
                streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step_by(s, s1, n, fin, rst);
            assert(streams_fresh(s) && peer_rx(s, s1, n));
            assert(!s.send_ended(3));
            crate::h3s_quits::lemma_resets_on(c0, c1, s, s1, fin, rst);
            crate::h3s_live::lemma_resets_new(c0, c1, s, s1, fin, rst);
        },
        (Some(s0), Some(s1)) => {
            crate::h3s_quits::lemma_resets_on(c0, c1, s0, s1, fin, rst);
            crate::h3s_live::lemma_resets_new(c0, c1, s0, s1, fin, rst);
        },
        (None, None) => {
            reveal(crate::h3s_quits::resets_on);
            reveal(crate::h3s_live::resets_new);
        },
    }
    assert(h3s_rx_step(c0, c1));
    if conn_peer_inv(c1) && exists|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>| #[trigger] conn_hist_sent(c0, c1, src, w, out) {
        assert forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) && (rst matches Some(id) ==> reset_at(c1, gs, id)) implies #[trigger] h3s_why(c1, gs) by {
            lemma_why_step(c0, c1, gs, rst, None);
        }
    }
    if conn_peer_inv(c1) && (c0.streams.streams is Some || conn_ended(c0)) {
        lemma_outs_kept_step(c0, c1);
    }
}

/// The ghost streams after a connection op: the new streams, else (they just ended) the state they ended in, else as
/// before.
pub open spec fn h3s_es_next(c0: SpecConn, c1: SpecConn, es: Option<Streams>) -> Option<Streams> {
    match (c0.streams.streams, c1.streams.streams) {
        (_, Some(s1)) => Some(s1),
        (Some(s0), None) => Some(
            choose|s1: Streams| s1.wf() && peer_rx(s0, s1, ev_pushed(c0.streams.events, c1.streams.events)),
        ),
        (None, None) => es,
    }
}

/// The combined step: a connection op with `h3s_rx_step` (every op but `stream_release` and `poll_stream_events`) keeps
/// the glue's invariant, over all four of `Some`/`None` streams before and after.
pub proof fn lemma_es_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, es)),
        ctrl_ready(es) ==> ctrl_ready(h3s_es_next(c0, c1, es)),
{
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    let v0 = event_views(c0.streams.events);
    let v1 = event_views(c1.streams.events);
    assert(v0.len() == c0.streams.events.len());
    assert(v1.len() == c1.streams.events.len());
    assert(v1 == v0 + n);
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            lemma_held_core(s0, s1, n, v0, v1);
        },
        (Some(s0), None) => {
            assert(exists|s1: Streams| s1.wf() && peer_rx(s0, s1, n));
            let s1 = choose|s1: Streams| s1.wf() && peer_rx(s0, s1, n);
            lemma_held_core(s0, s1, n, v0, v1);
            lemma_ended_by_close(c0, c1);
            if !h.v_closed() {
            assert forall|x: u64| #[trigger] h3s_tracks(h, x) implies !s1.is_released(x) && x / 4 < s1.peer_limit(
                x % 4 == 0,
            ) by {
                assert(s0.peer_limit(x % 4 == 0) <= s1.peer_limit(x % 4 == 0));
            }
            }
        },
        (None, Some(s1)) => {
            assert(es is None);
            let s = choose|s: Streams| streams_fresh(s) && peer_rx(s, s1, n);
            assert(v0 =~= Seq::<SpecStreamEvent>::empty());
            assert(v1 =~= n);
            assert(h3s_rel(s));
            assert(h3s_held(s, v0));
            assert forall|x: u64| #[trigger] h3s_suf_one(s, v0, x) by {
                assert(v0.len() == 0);
                assert(rx_of(v0, x) == Seq::<SpecStreamEvent>::empty());
                let h = s.rx_spec(x).events;
                assert(h.len() == 0);
                assert(h.subrange(0, 0) =~= Seq::<SpecStreamEvent>::empty());
            }
            assert(v1 =~= v0 + n);
            lemma_held_core(s, s1, n, v0, v1);
        },
        (None, None) => {
            assert(n.len() == 0);
            assert(v1 =~= v0);
            if es is Some {
                lemma_ended_no_revival(c0, c1);
            }
        },
    }
}

/// An op that leaves the streams alone (`crypto_read`, `crypto_write`, `poll_cid_updates`, `discard_closed`,
/// `crypto_drop`) keeps the invariant, the ended connection staying ended (`conn_ended.rs`).
pub proof fn lemma_es_same(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        c1.streams == c0.streams,
        conn_ended(c0) ==> conn_ended(c1),
    ensures
        h3s_es_inv(c1, h, es),
{
}

/// The glue's start: a connection with no streams and no event, and h3 tracking nothing.
pub proof fn lemma_es_init(c: SpecConn, h: SpecH3)
    requires
        c.streams.streams is None,
        c.streams.events.len() == 0,
        h3s_tracks_none(h),
    ensures
        h3s_es_inv(c, h, None),
{
}

/// The events still to feed (`rest`) are held ones of `es`: they name unreleased streams under the limit, and each
/// stream's are a suffix of its receive history (`None`: there are none).
pub open spec fn h3s_batch_ok(es: Option<Streams>, rest: Seq<SpecStreamEvent>) -> bool {
    match es {
        Some(s) => h3s_held(s, rest) && h3s_suf(s, rest),
        None => rest.len() == 0,
    }
}

/// A connection op that leaves the events alone keeps the batch (`lemma_held_core` with nothing pushed).
pub proof fn lemma_batch_step(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, rest: Seq<SpecStreamEvent>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        h3s_rx_step(c0, c1),
        c1.streams.events == c0.streams.events,
        h3s_batch_ok(es, rest),
    ensures
        h3s_batch_ok(h3s_es_next(c0, c1, es), rest),
{
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    assert(n =~= Seq::<SpecStreamEvent>::empty());
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            lemma_held_core(s0, s1, n, rest, rest);
            assert(rest + n =~= rest);
        },
        (Some(s0), None) => {
            let s1 = choose|s1: Streams| s1.wf() && peer_rx(s0, s1, n);
            lemma_held_core(s0, s1, n, rest, rest);
            assert(rest + n =~= rest);
        },
        (None, Some(s1)) => {
            // es is None: the batch is empty, and so is the held list
            assert(es is None);
            assert(rest.len() == 0);
            let s = choose|s: Streams| streams_fresh(s) && peer_rx(s, s1, n);
            assert forall|x: u64| #[trigger] h3s_suf_one(s1, rest, x) by {
                assert(rx_of(rest, x) =~= Seq::<SpecStreamEvent>::empty());
                let hh = s1.rx_spec(x).events;
                assert(hh.subrange(hh.len() as int, hh.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            }
        },
        (None, None) => {},
    }
}

/// Stream `x`'s events in the batch minus its first event are still the end of its history.
#[verifier::spinoff_prover]
proof fn lemma_suf_skip(s: Streams, rest: Seq<SpecStreamEvent>, x: u64)
    requires
        rest.len() > 0,
        h3s_suf_one(s, rest, x),
    ensures
        h3s_suf_one(s, rest.skip(1), x),
{
    lemma_rx_of_add(rest.take(1), rest.skip(1), x);
    assert(rest.take(1) + rest.skip(1) =~= rest);
    let r = rx_of(rest, x);
    let r1 = rx_of(rest.skip(1), x);
    let hh = s.rx_spec(x).events;
    assert(r.len() >= r1.len());
    assert(r1 =~= r.subrange(r.len() - r1.len(), r.len() as int));
    let a = hh.len() - r.len();
    assert(hh.subrange(hh.len() - r1.len(), hh.len() as int) =~= r1) by {
        assert forall|i: int| 0 <= i < r1.len() implies hh.subrange(hh.len() - r1.len(), hh.len() as int)[i] == r1[i] by {
            assert(hh.subrange(a, hh.len() as int)[r.len() - r1.len() + i] == r[r.len() - r1.len() + i]);
        }
    }
}

/// The batch minus its first event is a batch.
pub proof fn lemma_batch_skip(es: Option<Streams>, rest: Seq<SpecStreamEvent>)
    requires
        rest.len() > 0,
        h3s_batch_ok(es, rest),
    ensures
        h3s_batch_ok(es, rest.skip(1)),
{
    let s = es->0;
    assert forall|k: int| 0 <= k < rest.skip(1).len() implies #[trigger] h3s_held_one(s, rest.skip(1)[k]) by {
        assert(rest.skip(1)[k] == rest[k + 1]);
    }
    assert forall|x: u64| #[trigger] h3s_suf_one(s, rest.skip(1), x) by {
        assert(h3s_suf_one(s, rest, x));
        lemma_suf_skip(s, rest, x);
    }
}

/// `on_stream_data`'s G1 requires for the batch's first event (a Data event naming `x`): the stream is in the room
/// (unreleased, under the limit), so by pigeonhole h3's count leaves it a slot.
pub proof fn lemma_feed_room(s: Streams, h: SpecH3, e: SpecStreamEvent)
    requires
        s.wf(),
        h3_inv(h),
        !h.v_closed(),
        h3s_g1_core(h, Some(s)),
        h3s_held_one(s, e),
        e is Data,
    ensures
        e->Data_id % 4 == 0 && !h.v_req_known(e->Data_id) ==> h.v_req_count() < H3_MAX_PEER_STREAMS,
        e->Data_id % 4 == 2 && !h.v_uni_known(e->Data_id) ==> h.v_uni_count() < H3_MAX_PEER_UNI,
{
    let x = e->Data_id;
    lemma_g1_room(s, h);
    s.lemma_peer_room();
    s.lemma_removed_released();
    assert(x % 4 == 0 || x % 4 == 2);
    assert(x % 4 == 0 ==> s.peer_room(true).contains(x));
    assert(x % 4 == 2 ==> s.peer_room(false).contains(x));
    lemma_g1_pigeonhole(s, h, x);
}

/// After one h3 call on an event naming `id` (a request or peer uni stream the batch holds, or the stream a STOP_SENDING
/// event names), h3's table is still in the room: every other stream's tracking is as it was, and `id`'s is held.
pub proof fn lemma_g1_after(h0: SpecH3, h1: SpecH3, es: Option<Streams>, e: SpecStreamEvent)
    requires
        !h0.v_closed(),
        h3_inv(h0),
        h3_inv(h1),
        h3s_g1_core(h0, es),
        match e {
            SpecStreamEvent::StopSending { id, .. } => (id % 4 == 0 || id % 4 == 3) && (h1.v_req_known(id)
                ==> h0.v_req_known(id)),
            _ => es is Some && h3s_held_one(es->0, e),
        },
        v_frame(h0, h1, rx_or_stop_id(e)),
    ensures
        h3s_g1(h1, es),
{
    if !h1.v_closed() {
        let id = rx_or_stop_id(e)->0;
        assert forall|y: u64| #[trigger] h3s_tracks(h1, y) implies match es {
            Some(s) => !s.is_released(y) && y / 4 < s.peer_limit(y % 4 == 0),
            None => false,
        } by {
            if y != id {
                assert(h3s_tracks(h0, y));
            } else {
                match e {
                    SpecStreamEvent::StopSending { .. } => {
                        assert(h1.v_req_known(y) ==> h0.v_req_known(y));
                        assert(h3s_tracks(h0, y));
                    },
                    _ => {},
                }
            }
        }
    }
}

/// The stream an event is for: a receive event's, or the stream a STOP_SENDING names.
pub open spec fn rx_or_stop_id(e: SpecStreamEvent) -> Option<u64> {
    match e {
        SpecStreamEvent::Data { id, .. } => Some(id),
        SpecStreamEvent::Reset { id, .. } => Some(id),
        SpecStreamEvent::StopSending { id, .. } => Some(id),
    }
}

/// The glue releases stream `id` after feeding its terminal event `rest[0]` (h3 no longer tracks it): the connection's
/// `release` step keeps the glue's invariant and the batch. The terminal event is the last of `id`'s history (a
/// terminal event only last), so the stream's receiving part is terminal, and no later event of the batch names it.
pub proof fn lemma_es_release(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>, id: u64, rest: Seq<SpecStreamEvent>)
    requires
        h3s_es_inv(c0, h, es),
        conn_peer_inv(c1),
        conn_release_step(c0, c1, id),
        c0.streams.events.len() == 0,
        c1.streams.events == c0.streams.events,
        c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open,
        h3s_batch_ok(es, rest),
        rest.len() > 0,
        rx_event_id(rest[0]) == Some(id),
        ends_stream(rest[0]),
        !h3s_tracks(h, id),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, es)),
        h3s_batch_ok(h3s_es_next(c0, c1, es), rest.skip(1)),
{
    let s0 = es->0;
    assert(es is Some);
    lemma_batch_skip(es, rest);
    s0.lemma_rx_history();
    // `rest[0]` is `id`'s last event in the history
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
    let p = hh.len() - r.len();
    assert(hh.subrange(p, hh.len() as int)[0] == r[0]);
    assert(hh[p] == rest[0]);
    assert(recv_events_ok(hh, id));
    assert(p == hh.len() - 1);
    assert(r1.len() == 0);
    assert(s0.rx_ended(id));
    match c1.streams.streams {
        Some(s1) => {
            assert(c0.streams.streams == Some(s0));
            assert(release_step(s0, s1, id));
            s1.lemma_rx_history();
            assert(h3s_es_next(c0, c1, es) == Some(s1));
            assert(s1.rx_spec(id).events == hh);
            assert(s1.rx_ended(id));
            assert forall|x: u64| #[trigger] s1.is_released(x) implies s1.rx_ended(x) by {
                assert(s1.is_released(x) == (s0.is_released(x) || (x == id && (id % 4 == 0 || id % 4 == 2)
                    && s0.rx_live(id))));
                if x == id {
                    assert(s1.rx_ended(x));
                } else {
                    assert(s0.is_released(x));
                    assert(s0.rx_ended(x));
                    assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
                    s0.lemma_rx_history();
                    s1.lemma_rx_history();
                    assert(recv_events_ok(s0.rx_spec(x).events, x) && recv_events_ok(s1.rx_spec(x).events, x));
                    assert(s0.rx_spec(x).events.len() > 0 && ends_stream(s0.rx_spec(x).events.last()));
                    assert(s1.rx_spec(x).events.len() > 0 && ends_stream(s1.rx_spec(x).events.last()));
                    assert(s1.rx_ended(x));
                }
            }
            if !h.v_closed() {
                assert forall|x: u64| #[trigger] h3s_tracks(h, x) implies !s1.is_released(x) && x / 4 < s1.peer_limit(x % 4 == 0) by {
                    assert(x != id);
                    assert(!s0.is_released(x));
                    assert(s1.is_released(x) == (s0.is_released(x) || (x == id && (id % 4 == 0 || id % 4 == 2)
                        && s0.rx_live(id))));
                }
                assert(h3s_g1_core(h, Some(s1)));
            }
            assert(h3s_g1(h, Some(s1)));
            assert forall|k: int| 0 <= k < rest.skip(1).len() implies #[trigger] h3s_held_one(s1, rest.skip(1)[k]) by {
                let e = rest.skip(1)[k];
                assert(h3s_held_one(s0, e));
                if let Some(x) = rx_event_id(e) {
                    if x == id {
                        lemma_rx_of_nonempty(rest.skip(1), k, id);
                        assert(false);
                    }
                    assert(s1.is_released(x) == s0.is_released(x));
                }
            }
            assert forall|x: u64| #[trigger] h3s_suf_one(s1, rest.skip(1), x) by {
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
                assert(h3s_suf_one(s0, rest.skip(1), x));
            }
            let v1 = event_views(c1.streams.events);
            assert(v1.len() == 0);
            assert forall|x: u64| #[trigger] h3s_suf_one(s1, v1, x) by {
                assert(rx_of(v1, x) =~= Seq::<SpecStreamEvent>::empty());
                let h1 = s1.rx_spec(x).events;
                assert(h1.subrange(h1.len() as int, h1.len() as int) =~= Seq::<SpecStreamEvent>::empty());
            }
            assert(h3s_held(s1, v1));
            assert(h3s_rel(s1));
            assert(h3s_link(c1, Some(s1)));
        },
        None => {
            assert(c0.streams.streams is None);
            assert(h3s_es_next(c0, c1, es) == es);
            assert(conn_ended(c0));
            assert(conn_ended(c1));
            assert(c1.streams.events.len() == 0);
        },
    }
}

/// `poll_stream_events` hands the held events over (ruling H34F-R15): the streams take a `poll_steps` (what was taken
/// and the `StopSending` pendencies move, nothing else of a receiving part; releases and limits kept), none is held,
/// so the invariant holds of the streams after, and the events taken are a batch of the streams before and after.
pub proof fn lemma_es_poll(c0: SpecConn, c1: SpecConn, h: SpecH3, es: Option<Streams>)
    requires
        h3s_es_inv(c0, h, es),
        conn_poll_step(c0, c1),
        c1.streams.streams matches Some(s1) ==> s1.wf(),
        c1.streams.events.len() == 0,
        conn_ended(c0) ==> conn_ended(c1),
    ensures
        h3s_es_inv(c1, h, h3s_es_next(c0, c1, es)),
        h3s_batch_ok(es, event_views(c0.streams.events)),
        h3s_batch_ok(h3s_es_next(c0, c1, es), event_views(c0.streams.events)),
{
    let es1 = h3s_es_next(c0, c1, es);
    let v0 = event_views(c0.streams.events);
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(poll_steps(s0, s1, v0));
        assert forall|x: u64| #[trigger] s1.is_released(x) implies s1.rx_ended(x) by {
            assert(s0.is_released(x));
            assert(rx_same_but_take(s0.rx_spec(x), s1.rx_spec(x)));
        }
        assert forall|k: int| 0 <= k < v0.len() implies #[trigger] h3s_held_one(s1, v0[k]) by {
            assert(h3s_held_one(s0, v0[k]));
        }
        assert forall|x: u64| #[trigger] h3s_suf_one(s1, v0, x) by {
            assert(h3s_suf_one(s0, v0, x));
        }
        if !h.v_closed() {
            assert forall|x: u64| #[trigger] h3s_tracks(h, x) implies !s1.is_released(x) && x / 4 < s1.peer_limit(
                x % 4 == 0) by {
                assert(!s0.is_released(x) && x / 4 < s0.peer_limit(x % 4 == 0));
            }
        }
    }
    if let Some(s) = es1 {
        let v1 = event_views(c1.streams.events);
        assert(v1.len() == 0);
        assert forall|x: u64| #[trigger] h3s_suf_one(s, v1, x) by {
            assert(rx_of(v1, x) =~= Seq::<SpecStreamEvent>::empty());
            let hh = s.rx_spec(x).events;
            assert(hh.subrange(hh.len() as int, hh.len() as int) =~= Seq::<SpecStreamEvent>::empty());
        }
        assert(h3s_held(s, v1));
    }
}

} // verus!



