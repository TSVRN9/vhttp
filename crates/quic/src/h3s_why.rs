//! Why our side reset a request stream or stopped reading it (RFC 9114 §4.1, §4.1.1): each reset the application's word made
//! (`reset_ours`), not a STOP_SENDING, and each stop has a reason in what the stream's receive events carry and the GOAWAYs
//! we sent (`reset_why`, `stop_why`). An invariant
//! of the glue (`h3s_why`); a reason stays one as more arrives, so it is read off all the events the stream has had, read
//! or not. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::conn_ended::conn_ended;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_hist_by, conn_peer_inv, conn_reset_recorded, conn_stop_recorded, streams_fresh};
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::h3s_g1::{h3s_batch_ok, h3s_es_inv, h3s_rx_step, h3s_suf_one};
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::{h3s_rx_all, lemma_rx_next, rx_bt, rx_fed, rx_gone, rx_h3, rx_left, rx_one, rx_over, rx_upto};
#[cfg(verus_keep_ghost)]
use crate::h3_server_api::h3s_held_at;
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{data_of, ends_stream, event_views, lemma_data_of_add, recv_event_ok, recv_events_ok};
#[cfg(verus_keep_ghost)]
use crate::streams::{codes_kept, ev_pushed, hist_by, hist_core, hist_fresh, peer_rx, rx_event_id, rx_of, Streams};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::{h3_refused, h3_seen_ok, h3_trace, out_refused, reset_code_ok, stop_code_ok, rfc_h3_abort, tight, RfcH3Trace};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_limit::{h3_lim_ok, lim_stays};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_step::{h3_step_on_stream_data, h3_step_on_stream_reset};
use h3::api_spec::h3_view::SpecH3;
use h3::codes::{H3_REQUEST_CANCELLED, H3_REQUEST_INCOMPLETE};
use h3::conn::{Output, SpecOutput};
use h3::message::SpecRequest;
#[cfg(verus_keep_ghost)]
use h3::req_head::rfc_request_head;
use wire::varint::VARINT_MAX;

verus! {

/// Stream `x` with the receive events `e`, after the GOAWAYs `gs`, as `rfc_h3_abort` reads it.
pub open spec fn why_trace(e: Seq<SpecStreamEvent>, gs: Seq<u64>, x: u64) -> RfcH3Trace {
    RfcH3Trace { req: Map::empty().insert(x, data_of(e)), uni: Map::empty(), goaways: gs }
}

/// The receive events `e` gave h3 bytes, or the stream's end.
pub open spec fn read_some(e: Seq<SpecStreamEvent>) -> bool {
    data_of(e).len() > 0 || rx_over(e) && e.last() is Data
}

/// What a refusal of ours rests on beside the stream's own bytes: the GOAWAYs we sent, and whether the client's limit has room for no
/// answer at all (`tight`; and once h3 is closed nothing more is asked), and the requests whose response was refused.
/// `rejected` are the request streams h3 turned away before it wrote anything there (`crate::h3s_unsaid`).
pub struct Grounds {
    pub gs: Seq<u64>,
    pub tight: bool,
    pub refused: Set<u64>,
    pub rejected: ISet<u64>,
}

/// What the glue remembers of the requests that got no answer: those cancelled because the application's response was refused, and those h3
/// reset with H3_REQUEST_REJECTED.
pub ghost struct Turned {
    pub by: Map<u64, crate::api_spec::h3s_view::SpecRefusal>,
    pub rejected: ISet<u64>,
}

pub open spec fn grounds(h: SpecH3, refused: Map<u64, crate::api_spec::h3s_view::SpecRefusal>) -> Grounds {
    Grounds { gs: h.v_goaways(), tight: h.v_closed() || tight(h.v_peer_max_field_section()),
        refused: refused.dom().filter(|x: u64| h.v_closed() || crate::h3_server_api::refusal_ok(h.v_peer_max_field_section(), refused[x])),
        rejected: ISet::full(),
    }
}

/// `grounds`, and which streams h3 rejected.
pub open spec fn grounds_of(h: SpecH3, t: Turned) -> Grounds {
    Grounds { rejected: t.rejected, ..grounds(h, t.by) }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# If a client-initiated
//# stream terminates without enough of the HTTP message to provide a
//# complete response, the server SHOULD abort its response stream with
//# the error code H3_REQUEST_INCOMPLETE.
//
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# When a server abandons a
//# response after partial processing, it SHOULD abort its response
//# stream with the error code H3_REQUEST_CANCELLED.
/// We may stop reading request stream `x`, its receive events `e`, with `c`:
/// - its bytes are a request RFC 9114 has us abort, or a GOAWAY of ours excluded it (`rfc_h3_abort`);
/// - or its request went to the application, whose response was refused (ruling REJ-R1: more than the client's
///   SETTINGS_MAX_FIELD_SECTION_SIZE allows, or one HTTP/3 cannot send).
/// We reject a request h3 answers itself only if not even that answer fits the client's limit.
pub open spec fn stop_why(e: Seq<SpecStreamEvent>, gs: Grounds, x: u64, c: u64) -> bool {
    &&& x % 4 == 0 && read_some(e)
    &&& {
        ||| rfc_h3_abort(why_trace(e, gs.gs, x), x, rx_over(e) && e.last() is Data, c)
        ||| c == H3_REQUEST_CANCELLED && rfc_request_head(data_of(e)) is Some
    }
    &&& c == h3::codes::H3_REQUEST_REJECTED ==> gs.tight || gs.gs.len() > 0 && x >= gs.gs.last()
    &&& c == H3_REQUEST_CANCELLED ==> gs.refused.contains(x)
}

/// We may reset it with `c`: for what we may stop reading it, but never with H3_NO_ERROR; or the client reset it.
pub open spec fn reset_why(e: Seq<SpecStreamEvent>, gs: Grounds, x: u64, c: u64) -> bool {
    ||| {
        &&& stop_why(e, gs, x, c)
        &&& c != h3::codes::H3_NO_ERROR
        &&& c == h3::codes::H3_REQUEST_REJECTED ==> gs.rejected.contains(x)
    }
    ||| x % 4 == 0 && rx_over(e) && e.last() is Reset && (c == H3_REQUEST_INCOMPLETE || c == H3_REQUEST_CANCELLED)
}

/// Near what `stop_why` allows: a whole request head alone is no ground to cancel, its response must have been refused; and with
/// room for h3's own answer and no GOAWAY, no request is stopped as rejected.
pub proof fn lemma_stop_why_rejects(e: Seq<SpecStreamEvent>, gs: Grounds, x: u64)
    ensures
        !gs.refused.contains(x) ==> !stop_why(e, gs, x, H3_REQUEST_CANCELLED),
        !gs.tight && gs.gs.len() == 0 ==> !stop_why(e, gs, x, h3::codes::H3_REQUEST_REJECTED),
{
}

/// `reset_why` of stream `x`, if our side reset it.
pub open spec fn reset_one(s: Streams, gs: Grounds, x: u64) -> bool {
    s.reset_ours(x) ==> reset_why(s.rx_spec(x).events, gs, x, s.reset_code(x)->0)
}

/// `stop_why` of stream `x`, if we stopped reading it, and then some byte of it was there.
pub open spec fn stop_one(s: Streams, gs: Grounds, x: u64) -> bool {
    s.rx_spec(x).stop matches Some(c) ==> stop_why(s.rx_spec(x).events, gs, x, c) && data_of(s.rx_spec(x).events).len() > 0
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// A reset that answers the client's STOP_SENDING never says H3_REQUEST_REJECTED (`crate::send_stream::echo_code`).
pub open spec fn echo_one(s: Streams, x: u64) -> bool {
    s.reset_rec(x) matches Some(r) ==> r.0 == h3::codes::H3_REQUEST_REJECTED ==> r.1
}

pub open spec fn why_one(s: Streams, gs: Grounds, x: u64) -> bool {
    reset_one(s, gs, x) && stop_one(s, gs, x) && echo_one(s, x)
}

/// `reset_one` of one stream of connection `c`.
pub open spec fn reset_at(c: SpecConn, gs: Grounds, x: u64) -> bool {
    c.streams.streams matches Some(s) ==> reset_one(s, gs, x)
}

/// `stop_one` of one stream of connection `c`.
pub open spec fn stop_at(c: SpecConn, gs: Grounds, x: u64) -> bool {
    c.streams.streams matches Some(s) ==> stop_one(s, gs, x)
}

/// The glue's invariant: `why_one` of every stream, while the connection has streams.
#[verifier::opaque]
pub open spec fn h3s_why(c: SpecConn, gs: Grounds) -> bool {
    c.streams.streams matches Some(s) ==> forall|x: u64| #[trigger] why_one(s, gs, x)
}

/// h3's output `o`, if a reset or a stop, has a reason in what connection `c` received.
pub open spec fn out_why(c: SpecConn, gs: Grounds, o: SpecOutput) -> bool {
    match o {
        SpecOutput::ResetStream { stream_id, code } => code <= VARINT_MAX && (c.streams.streams matches Some(s) ==> reset_why(
            s.rx_spec(stream_id).events,
            gs,
            stream_id,
            code,
        )),
        SpecOutput::StopSending { stream_id, code } => code <= VARINT_MAX && (c.streams.streams matches Some(s) ==> stop_why(
            s.rx_spec(stream_id).events,
            gs,
            stream_id,
            code,
        ) && data_of(s.rx_spec(stream_id).events).len() > 0),
        _ => true,
    }
}

/// Every reason for a reset or a stop still to make in `c0` is one in `c1`.
#[verifier::opaque]
pub open spec fn outs_kept(c0: SpecConn, c1: SpecConn) -> bool {
    forall|gs: Grounds, o: Seq<SpecOutput>| outs_why(c0, gs, o) ==> #[trigger] outs_why(c1, gs, o)
}

pub proof fn lemma_outs_kept_refl(c: SpecConn)
    ensures
        outs_kept(c, c),
{
    reveal(outs_kept);
}

/// `out_why` of each of h3's outputs.
#[verifier::opaque]
pub open spec fn outs_why(c: SpecConn, gs: Grounds, o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() ==> out_why(c, gs, #[trigger] o[i])
}

/// The GOAWAYs of `g1` exclude what those of `g0` did, and a limit too tight stays so.
pub open spec fn goaways_more(g0: Grounds, g1: Grounds) -> bool {
    &&& g0.gs.len() > 0 ==> g1.gs.len() > 0 && g1.gs.last() <= g0.gs.last()
    &&& g0.tight ==> g1.tight
    &&& g0.refused.subset_of(g1.refused)
    &&& g0.rejected.subset_of(g1.rejected)
}

/// A call that leaves h3 open leaves its limit, once there is one.
pub proof fn lemma_grounds_more(h0: SpecH3, h1: SpecH3, rf: Turned, rf1: Turned)
    requires
        h0.v_closed() ==> h1.v_closed(),
        h1.v_goaways() == h0.v_goaways(),
        lim_stays(h0, h1),
        rf1.by == rf.by,
        rf.rejected.subset_of(rf1.rejected),
    ensures
        goaways_more(grounds_of(h0, rf), grounds_of(h1, rf1)),
{
    reveal(crate::h3_server_api::refusal_ok);
}

/// What h3 may stop reading the stream for in the events `f`, it may in the events `e` they begin.
proof fn lemma_abort_more(f: Seq<SpecStreamEvent>, e: Seq<SpecStreamEvent>, g0: Seq<u64>, g1: Seq<u64>, x: u64, c: u64)
    requires
        rfc_h3_abort(why_trace(f, g0, x), x, rx_over(f) && f.last() is Data, c),
        x % 4 == 0,
        f.is_prefix_of(e),
        rx_over(f) ==> e == f,
        g0.len() > 0 ==> g1.len() > 0 && g1.last() <= g0.last(),
    ensures
        rfc_h3_abort(why_trace(e, g1, x), x, rx_over(e) && e.last() is Data, c),
{
    hide(rfc_h3_abort);
    let t = e.skip(f.len() as int);
    assert(e =~= f + t);
    lemma_data_of_add(f, t);
    assert(data_of(e) =~= data_of(f) + data_of(t));
    let (t0, t1) = (why_trace(f, g0, x), why_trace(e, g1, x));
    assert(t0.req[x] == data_of(f) && t1.req[x] == data_of(e));
    h3::api_spec::h3_stays::lemma_abort_stays(t0, t1, x, rx_over(f) && f.last() is Data, rx_over(e) && e.last() is Data, c);
}

/// A reason in the events `f` is one in the events `e` they begin.
pub proof fn lemma_why_more(f: Seq<SpecStreamEvent>, e: Seq<SpecStreamEvent>, g0: Grounds, g1: Grounds, x: u64, c: u64)
    requires
        reset_why(f, g0, x, c) || stop_why(f, g0, x, c),
        f.is_prefix_of(e),
        recv_events_ok(e, x),
        goaways_more(g0, g1),
    ensures
        reset_why(f, g0, x, c) ==> reset_why(e, g1, x, c),
        stop_why(f, g0, x, c) ==> stop_why(e, g1, x, c),
        data_of(e).len() >= data_of(f).len(),
{
    let t = e.skip(f.len() as int);
    assert(e =~= f + t);
    lemma_data_of_add(f, t);
    assert(data_of(e) =~= data_of(f) + data_of(t));
    if rx_over(f) {
        assert(recv_event_ok(e[f.len() - 1], x, f.len() - 1 == e.len() - 1));
        assert(e =~= f);
    }
    if x % 4 == 0 && rfc_h3_abort(why_trace(f, g0.gs, x), x, rx_over(f) && f.last() is Data, c) {
        lemma_abort_more(f, e, g0.gs, g1.gs, x, c);
    }
    h3::req_head::lemma_request_head_stays(data_of(f), data_of(t));
}

/// A connection op: `rst` is the one stream our side may have reset in it, `stp` the one it may have stopped reading.
pub proof fn lemma_why_step(c0: SpecConn, c1: SpecConn, gs: Grounds, rst: Option<u64>, stp: Option<u64>)
    requires
        h3s_why(c0, gs),
        h3s_rx_step(c0, c1),
        conn_peer_inv(c1),
        exists|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>| #[trigger] conn_hist_by(c0, c1, src, w, out, stp),
        (c0.streams.streams, c1.streams.streams) matches (Some(s0), Some(s1)) ==> forall|x: u64| #[trigger]
            s1.reset_ours(x) ==> s0.reset_ours(x) || rst == Some(x),
        rst matches Some(id) ==> reset_at(c1, gs, id),
        stp matches Some(id) ==> stop_at(c1, gs, id),
    ensures
        h3s_why(c1, gs),
{
    reveal(h3s_why);
    reveal(hist_core);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    if let Some(s1) = c1.streams.streams {
        s1.lemma_rx_history();
        assert forall|x: u64| #[trigger] why_one(s1, gs, x) by {
            assert(echo_one(s1, x)) by {
                if let Some(s0) = c0.streams.streams {
                    assert(why_one(s0, gs, x));
                    assert(codes_kept(s0, s1));
                    let (src, w, out) = choose|src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>| #[trigger] conn_hist_by(c0, c1, src, w, out, stp);
                    assert(crate::streams::stops_from(s0, s1, src));
                    assert(crate::streams::stop_rec(s1.reset_rec(x), x, src) || s1.reset_rec(x) == s0.reset_rec(x));
                }
            }
            if s1.rx_spec(x).stop is Some && stp != Some(x) {
                assert(c0.streams.streams is Some);
                let s0 = c0.streams.streams->0;
                assert(why_one(s0, gs, x));
                assert(s1.rx_spec(x).stop == s0.rx_spec(x).stop);
                assert(peer_rx(s0, s1, n));
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
                lemma_why_more(s0.rx_spec(x).events, s1.rx_spec(x).events, gs, gs, x, s1.rx_spec(x).stop->0);
            }
            if s1.reset_ours(x) && rst != Some(x) {
                assert(c0.streams.streams is Some);
                let s0 = c0.streams.streams->0;
                assert(why_one(s0, gs, x));
                assert(codes_kept(s0, s1));
                assert(s1.reset_rec(x) == s0.reset_rec(x));
                assert(peer_rx(s0, s1, n));
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
                lemma_why_more(s0.rx_spec(x).events, s1.rx_spec(x).events, gs, gs, x, s1.reset_code(x)->0);
            }
        }
    }
}

/// With events still to feed, a connection without streams has ended.
pub proof fn lemma_link_ended(c: SpecConn, h: SpecH3, es: Option<Streams>, rest: Seq<SpecStreamEvent>)
    requires
        h3s_es_inv(c, h, es),
    ensures
        rest.len() > 0 && h3s_batch_ok(es, rest) ==> c.streams.streams is Some || conn_ended(c),
{
}

/// The reasons of outputs still to apply stay reasons over a connection op.
pub proof fn lemma_outs_why_step(c0: SpecConn, c1: SpecConn, gs: Grounds, o: Seq<SpecOutput>)
    requires
        outs_why(c0, gs, o),
        h3s_rx_step(c0, c1),
        conn_peer_inv(c1),
        c0.streams.streams is Some || conn_ended(c0),
    ensures
        outs_why(c1, gs, o),
{
    reveal(outs_why);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    if let Some(s1) = c1.streams.streams {
        s1.lemma_rx_history();
        let s0 = c0.streams.streams->0;
        assert(peer_rx(s0, s1, n));
        assert forall|i: int| 0 <= i < o.len() implies out_why(c1, gs, #[trigger] o[i]) by {
            assert(out_why(c0, gs, o[i]));
            if let SpecOutput::ResetStream { stream_id: x, code } = o[i] {
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
                lemma_why_more(s0.rx_spec(x).events, s1.rx_spec(x).events, gs, gs, x, code);
            }
            if let SpecOutput::StopSending { stream_id: x, code } = o[i] {
                assert(s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x));
                lemma_why_more(s0.rx_spec(x).events, s1.rx_spec(x).events, gs, gs, x, code);
            }
        }
    }
}

/// `lemma_outs_why_step` of one output. A connection that had no streams has none reset or stopped in them.
pub proof fn lemma_out_why_step(c0: SpecConn, c1: SpecConn, gs: Grounds, o: SpecOutput)
    requires
        out_why(c0, gs, o),
        h3s_rx_step(c0, c1),
        conn_peer_inv(c1),
        c0.streams.streams is Some || conn_ended(c0),
    ensures
        out_why(c1, gs, o),
{
    reveal(outs_why);
    let l = seq![o];
    lemma_outs_why_step(c0, c1, gs, l);
    assert(out_why(c1, gs, l[0]));
}

pub proof fn lemma_outs_kept_step(c0: SpecConn, c1: SpecConn)
    requires
        h3s_rx_step(c0, c1),
        conn_peer_inv(c1),
        c0.streams.streams is Some || conn_ended(c0),
    ensures
        outs_kept(c0, c1),
{
    reveal(outs_kept);
    assert forall|gs: Grounds, o: Seq<SpecOutput>| outs_why(c0, gs, o) implies #[trigger] outs_why(c1, gs, o) by {
        lemma_outs_why_step(c0, c1, gs, o);
    }
}

/// The GOAWAY we send now excludes no less than those before.
pub proof fn lemma_why_goaway(c: SpecConn, g0: Grounds, g1: Grounds)
    requires
        h3s_why(c, g0),
        goaways_more(g0, g1),
        conn_peer_inv(c),
    ensures
        h3s_why(c, g1),
{
    reveal(h3s_why);
    if let Some(s) = c.streams.streams {
        s.lemma_rx_history();
        assert forall|x: u64| #[trigger] why_one(s, g1, x) by {
            assert(why_one(s, g0, x));
            if s.reset_ours(x) {
                let e = s.rx_spec(x).events;
                assert(recv_events_ok(e, x));
                lemma_why_more(e, e, g0, g1, x, s.reset_code(x)->0);
            }
            if let Some(k) = s.rx_spec(x).stop {
                let e = s.rx_spec(x).events;
                assert(recv_events_ok(e, x));
                lemma_why_more(e, e, g0, g1, x, k);
            }
        }
    }
}

/// An op that leaves the events, the resets and the stops on record: a release, a poll, or one that leaves the streams alone.
pub proof fn lemma_why_same(c0: SpecConn, c1: SpecConn, gs: Grounds)
    requires
        h3s_why(c0, gs),
        match (c0.streams.streams, c1.streams.streams) {
            (_, None) => true,
            (Some(s0), Some(s1)) => {
                &&& forall|x: u64| (#[trigger] s1.rx_spec(x)).events == s0.rx_spec(x).events && s1.rx_spec(x).stop == s0.rx_spec(x).stop
                &&& forall|x: u64| #[trigger] s1.reset_ours(x) ==> s0.reset_ours(x)
                &&& codes_kept(s0, s1)
                &&& forall|x: u64| s0.reset_rec(x) is None ==> crate::streams::stop_rec(#[trigger] s1.reset_rec(x), x, ISet::empty())
            },
            (None, Some(_)) => false,
        },
    ensures
        h3s_why(c1, gs),
{
    reveal(h3s_why);
    if let Some(s1) = c1.streams.streams {
        let s0 = c0.streams.streams->0;
        assert forall|x: u64| #[trigger] why_one(s1, gs, x) by {
            assert(s1.rx_spec(x).events == s0.rx_spec(x).events && s1.rx_spec(x).stop == s0.rx_spec(x).stop);
            assert(why_one(s0, gs, x));
            assert(echo_one(s1, x)) by {
                if s0.reset_rec(x) is None {
                    assert(crate::streams::stop_rec(s1.reset_rec(x), x, ISet::empty()));
                }
            }
            if s1.reset_ours(x) {
                assert(s1.reset_rec(x) == s0.reset_rec(x));
            }
        }
    }
}

/// Our reset of stream `id` with `code`, which has a reason.
pub proof fn lemma_why_reset(c0: SpecConn, c1: SpecConn, gs: Grounds, id: u64, code: u64)
    requires
        h3s_why(c0, gs),
        h3s_rx_step(c0, c1),
        conn_peer_inv(c1),
        conn_reset_recorded(c0, c1, id, code),
        out_why(c0, gs, SpecOutput::ResetStream { stream_id: id, code }),
        code <= VARINT_MAX,
        c0.streams.streams is None ==> (c1.streams.streams matches Some(s1) ==> hist_fresh(s1)),
    ensures
        reset_at(c1, gs, id),
{
    reveal(h3s_why);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    if let Some(s1) = c1.streams.streams {
        s1.lemma_rx_history();
        if let Some(s0) = c0.streams.streams {
            assert(peer_rx(s0, s1, n));
            let (e0, e1) = (s0.rx_spec(id).events, s1.rx_spec(id).events);
            assert(e1 == e0 + rx_of(n, id));
            assert(why_one(s0, gs, id));
            if s1.reset_ours(id) {
                lemma_why_more(e0, e1, gs, gs, id, s1.reset_code(id)->0);
            }
        } else {
            assert(s1.reset_rec(id) is None);
        }
    }
}

/// Our stop of stream `id` with `code`, which has a reason.
pub proof fn lemma_why_stopped(c0: SpecConn, c1: SpecConn, gs: Grounds, id: u64, code: u64)
    requires
        h3s_why(c0, gs),
        h3s_rx_step(c0, c1),
        conn_peer_inv(c1),
        conn_stop_recorded(c0, c1, id, code),
        out_why(c0, gs, SpecOutput::StopSending { stream_id: id, code }),
        c0.streams.streams is None ==> (c1.streams.streams matches Some(s1) ==> hist_fresh(s1)),
    ensures
        stop_at(c1, gs, id),
{
    reveal(h3s_why);
    let n = ev_pushed(c0.streams.events, c1.streams.events);
    if let Some(s1) = c1.streams.streams {
        s1.lemma_rx_history();
        if let Some(s0) = c0.streams.streams {
            assert(peer_rx(s0, s1, n));
            let (e0, e1) = (s0.rx_spec(id).events, s1.rx_spec(id).events);
            assert(e1 == e0 + rx_of(n, id));
            assert(why_one(s0, gs, id));
            if let Some(k) = s1.rx_spec(id).stop {
                lemma_why_more(e0, e1, gs, gs, id, k);
            }
        } else {
            assert(s1.rx_spec(id).stop is None);
        }
    }
}

// =============================================================================
// Where h3's resets and stops come from
// =============================================================================

/// h3's output `i` of a call on request stream `id` refuses it with `code`: h3 was reading the stream, or a GOAWAY of ours
/// excluded it, and then the code says so.
proof fn lemma_why_refused(h0: SpecH3, h1: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, i: int, code: u64)
    requires
        !h0.v_closed(),
        id % 4 == 0,
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        0 <= i < o1.len(),
        ({
            let x = h3::conn::outs_view(o1)[i];
            x == (SpecOutput::ResetStream { stream_id: id, code }) || x == (SpecOutput::StopSending { stream_id: id, code })
        }),
    ensures
        h1.v_goaways() == h0.v_goaways(),
        h0.v_req_receiving(id) || !h0.v_req_known(id) && (h3::api_spec::h3_vocab::v_rejected_id(h0, id) ==> code == h3::codes::H3_REQUEST_REJECTED),
{
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    let o = h3::conn::outs_view(o1);
    if !h0.v_req_receiving(id) {
        if h0.v_req_known(id) {
            assert(o.len() == o1.len());
            assert(o =~= Seq::<SpecOutput>::empty());
        } else if h3::api_spec::h3_vocab::v_rejected_id(h0, id) {
            assert(o == h3::conn::rejected_outs(id, fin));
        }
    }
}

/// What h3 refused stream `id` for is said by the events fed, the last of them this one.
#[verifier::spinoff_prover]
proof fn lemma_why_code(h0: SpecH3, f0: Seq<SpecStreamEvent>, f1: Seq<SpecStreamEvent>, id: u64, data: Seq<u8>, fin: bool, code: u64, rf: Turned)
    requires
        rx_h3(h0, f0, id),
        !rx_over(f0),
        f1 == f0.push(SpecStreamEvent::Data { id, data, fin }),
        data_of(f1) == data_of(f0) + data,
        id % 4 == 0,
        data.len() > 0 || fin,
        h0.v_req_receiving(id) || !h0.v_req_known(id) && (h3::api_spec::h3_vocab::v_rejected_id(h0, id) ==> code == h3::codes::H3_REQUEST_REJECTED),
        rfc_h3_abort(h3_trace(h0, id, data), id, fin, code),
        stop_code_ok(h0, id, code),
    ensures
        code <= VARINT_MAX,
        stop_why(f1, grounds_of(h0, rf), id, code),
{
    let gs = grounds_of(h0, rf);
    let t = h3_trace(h0, id, data);
    assert(f1.last() == (SpecStreamEvent::Data { id, data, fin }));
    h3::api_spec::h3_codes::lemma_req_code(t.req[id], h3::request::Phase::AwaitHeaders, Seq::empty(), fin);
    let w = why_trace(f1, gs.gs, id);
    assert(w.req[id] == data_of(f1));
    if h0.v_req_receiving(id) || !h3::api_spec::h3_vocab::v_rejected_id(h0, id) {
        if !h0.v_req_receiving(id) {
            assert(f0.len() == 0);
            assert(data_of(f0) == Seq::<u8>::empty());
        }
        assert(t.req[id] =~= data_of(f1));
    }
    assert(rfc_h3_abort(w, id, fin, code));
}

/// `on_stream_data` on the batch's first event: each reset and stop it outputs has a reason in the events fed.
pub proof fn lemma_why_data(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, rf: Turned)
    requires
        es is Some,
        es->0.wf(),
        c.streams.streams is Some ==> es == c.streams.streams,
        bt.len() > 0,
        bt[0] == (SpecStreamEvent::Data { id, data, fin }),
        h3s_batch_ok(es, bt),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3s_rx_all(c, h0, es, bt, None),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_refused(h0, id, data, fin, h3::conn::outs_view(o1)),
    ensures
        outs_why(c, grounds_of(h1, crate::h3s_unsaid::turned_next(rf, h3::conn::outs_view(o1), id)), h3::conn::outs_view(o1)),
{
    reveal(outs_why);
    reveal(h3_refused);
    reveal(h3s_rx_all);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    let o = h3::conn::outs_view(o1);
    let rf1 = crate::h3s_unsaid::turned_next(rf, o, id);
    let gs = grounds_of(h1, rf1);
    crate::h3s_unsaid::lemma_turned_more(rf, o, id);
    let s = es->0;
    s.lemma_rx_history();
    assert(h3s_suf_one(s, bt, id));
    lemma_rx_next(c, s, bt, id);
    let f0 = rx_fed(c, s, bt, id);
    let f1 = rx_fed(c, s, bt.skip(1), id);
    assert(rx_one(c, h0, es, rx_gone(c, bt), rx_bt(bt, None, id), id));
    assert(rx_upto(h0, s, s.rx_spec(id).events.len() - rx_left(c, bt, id), id));
    assert(f1.last() == bt[0]);
    assert forall|i: int| 0 <= i < o.len() implies out_why(c, gs, #[trigger] o[i]) by {
        let t = h3_trace(h0, id, data);
        assert(out_refused(t, id, fin, o[i]));
        let cause = match o[i] {
            SpecOutput::ResetStream { stream_id, code } => Some((stream_id, code)),
            SpecOutput::StopSending { stream_id, code } => Some((stream_id, code)),
            _ => None,
        };
        if let Some((stream_id, code)) = cause {
            assert(id % 4 == 0 && stream_id == id);
            lemma_why_refused(h0, h1, id, data, fin, o1, i, code);
            assert(o[i] is ResetStream ==> reset_code_ok(h0, id, code));
            assert(stop_code_ok(h0, id, code));
            assert(f1.is_prefix_of(s.rx_spec(id).events));
            assert(recv_events_ok(s.rx_spec(id).events, id));
            assert(recv_event_ok(s.rx_spec(id).events[f1.len() - 1], id, f1.len() == s.rx_spec(id).events.len()));
            lemma_why_code(h0, f0, f1, id, data, fin, code, rf1);
            if o[i] is ResetStream && code == h3::codes::H3_REQUEST_REJECTED {
                crate::h3s_unsaid::lemma_turned_has(rf, o, id, i);
            }
            lemma_why_more(f1, s.rx_spec(id).events, gs, gs, id, code);
        }
    }
}

/// `on_stream_reset` on the batch's first event.
pub proof fn lemma_why_client(c: SpecConn, h0: SpecH3, h1: SpecH3, es: Option<Streams>, bt: Seq<SpecStreamEvent>, id: u64, code: u64, unread: bool, o1: Seq<Output>, rf: Turned)
    requires
        es is Some,
        es->0.wf(),
        c.streams.streams is Some ==> es == c.streams.streams,
        bt.len() > 0,
        bt[0] == (SpecStreamEvent::Reset { id, code }),
        h3s_batch_ok(es, bt),
        c.streams.events.len() == 0,
        !h0.v_closed(),
        h3_step_on_stream_reset(h0, h1, id, code, unread, Seq::empty(), o1),
    ensures
        outs_why(c, grounds_of(h1, rf), h3::conn::outs_view(o1)),
{
    reveal(outs_why);
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    let o = h3::conn::outs_view(o1);
    let gs = grounds_of(h1, rf);
    let s = es->0;
    s.lemma_rx_history();
    assert(h3s_suf_one(s, bt, id));
    lemma_rx_next(c, s, bt, id);
    let f1 = rx_fed(c, s, bt.skip(1), id);
    assert(f1.last() == bt[0]);
    assert forall|i: int| 0 <= i < o.len() implies out_why(c, gs, #[trigger] o[i]) by {
        if let SpecOutput::ResetStream { stream_id, code: k } = o[i] {
            assert(id % 4 == 0 && stream_id == id && (k == H3_REQUEST_INCOMPLETE || k == H3_REQUEST_CANCELLED));
            assert(reset_why(f1, gs, id, k));
            assert(recv_events_ok(s.rx_spec(id).events, id));
            lemma_why_more(f1, s.rx_spec(id).events, gs, gs, id, k);
        }
    }
}

/// A request the application may still answer may be cancelled: its head arrived.
pub proof fn lemma_why_answerable(c: SpecConn, h: SpecH3, held: Map<u64, SpecRequest>, es: Option<Streams>, id: u64, rf: Turned)
    requires
        c.streams.streams is Some ==> es == c.streams.streams,
        es matches Some(s) ==> s.wf(),
        h3s_held_at(h, held, None),
        h.v_req_answerable(id),
        !h.v_closed(),
        id % 4 == 0,
        h3s_rx_all(c, h, es, Seq::empty(), None),
        rf.by.contains_key(id),
        crate::h3_server_api::refusal_ok(h.v_peer_max_field_section(), rf.by[id]),
    ensures
        out_why(c, grounds_of(h, rf), SpecOutput::ResetStream { stream_id: id, code: H3_REQUEST_CANCELLED }),
        out_why(c, grounds_of(h, rf), SpecOutput::StopSending { stream_id: id, code: H3_REQUEST_CANCELLED }),
{
    reveal(h3s_held_at);
    reveal(h3s_rx_all);
    if let Some(s) = c.streams.streams {
        s.lemma_rx_history();
        let e = s.rx_spec(id).events;
        let k = e.len() - rx_left(c, Seq::empty(), id);
        assert(rx_one(c, h, es, rx_gone(c, Seq::empty()), rx_bt(Seq::empty(), None, id), id));
        assert(rx_upto(h, s, k, id));
        let f = e.take(k);
        let b = h.v_req_hist(id).0;
        assert(held.contains_key(id));
        let d = data_of(f);
        assert(d =~= b + d.skip(b.len() as int));
        h3::req_head::lemma_request_head_stays(b, d.skip(b.len() as int));
        h3::req_head::lemma_request_head_some(d);
        assert(stop_why(f, grounds_of(h, rf), id, H3_REQUEST_CANCELLED));
        assert(recv_events_ok(e, id));
        lemma_why_more(f, e, grounds_of(h, rf), grounds_of(h, rf), id, H3_REQUEST_CANCELLED);
    }
}

/// `on_stop_sending` outputs no reset and no stop.
pub proof fn lemma_why_stop(c: SpecConn, h0: SpecH3, h1: SpecH3, id: u64, code: u64, o1: Seq<Output>, rf: Turned)
    requires
        !h0.v_closed(),
        h3::api_spec::h3_step::h3_step_on_stop_sending(h0, h1, id, code, Seq::empty(), o1),
    ensures
        outs_why(c, grounds_of(h1, rf), h3::conn::outs_view(o1)),
{
    h3::api_spec::h3_codes::lemma_added_empty(o1);
    lemma_why_none(c, grounds_of(h1, rf), h3::conn::outs_view(o1));
}

/// The reasons after h3 was given bytes: a limit too tight before is so still (`h3_limit`).
pub proof fn lemma_why_told(c: SpecConn, h0: SpecH3, h1: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>, rf: Turned, rf1: Turned)
    requires
        conn_peer_inv(c),
        h3_step_on_stream_data(h0, h1, id, data, fin, Seq::empty(), o1),
        h3_lim_ok(h0),
        h3_seen_ok(h0),
        h3_seen_ok(h1),
        h3::api::h3_inv(h0),
        h3::api::h3_inv(h1),
        h0.v_closed() ==> h1.v_closed(),
        h1.v_goaways() == h0.v_goaways(),
        rf1.by == rf.by,
        rf.rejected.subset_of(rf1.rejected),
    ensures
        h3s_why(c, grounds_of(h0, rf)) ==> h3s_why(c, grounds_of(h1, rf1)),
{
    h3::api_spec::h3_limit::lemma_lim_on_stream_data(h0, h1, id, data, fin, o1);
    lemma_grounds_more(h0, h1, rf, rf1);
    if h3s_why(c, grounds_of(h0, rf)) {
        lemma_why_goaway(c, grounds_of(h0, rf), grounds_of(h1, rf1));
    }
}

/// And after a call that brings none.
pub proof fn lemma_why_untold(c: SpecConn, h0: SpecH3, h1: SpecH3, rf: Turned)
    requires
        conn_peer_inv(c),
        h0.v_closed() ==> h1.v_closed(),
        h1.v_goaways() == h0.v_goaways(),
        h1.v_closed() || h1.v_peer_max_field_section() == h0.v_peer_max_field_section(),
    ensures
        h3s_why(c, grounds_of(h0, rf)) ==> h3s_why(c, grounds_of(h1, rf)),
{
    if h3s_why(c, grounds_of(h0, rf)) {
        lemma_why_goaway(c, grounds_of(h0, rf), grounds_of(h1, rf));
    }
}

/// What a view shows of the glue's reasons.
pub proof fn lemma_why_shown(c: SpecConn, h: SpecH3, t: Turned)
    requires
        conn_peer_inv(c),
        h3s_why(c, grounds_of(h, t)),
    ensures
        h3s_why(c, grounds(h, t.by)),
{
    lemma_why_goaway(c, grounds_of(h, t), grounds(h, t.by));
}

/// One more response refused is a reason more.
pub proof fn lemma_why_refused_more(c: SpecConn, h: SpecH3, r0: Turned, id: u64, f: crate::api_spec::h3s_view::SpecRefusal)
    requires
        conn_peer_inv(c),
        crate::h3_server_api::refusal_ok(h.v_peer_max_field_section(), f),
    ensures
        h3s_why(c, grounds_of(h, r0)) ==> h3s_why(c, grounds_of(h, Turned { by: r0.by.insert(id, f), ..r0 })),
{
    let r1 = Turned { by: r0.by.insert(id, f), ..r0 };
    if h3s_why(c, grounds_of(h, r0)) {
        lemma_why_goaway(c, grounds_of(h, r0), grounds_of(h, r1));
    }
}

/// Outputs with no reset and no stop.
pub proof fn lemma_why_none(c: SpecConn, gs: Grounds, o: Seq<SpecOutput>)
    requires
        forall|i: int| 0 <= i < o.len() ==> !(#[trigger] o[i] is ResetStream || o[i] is StopSending),
    ensures
        outs_why(c, gs, o),
{
    reveal(outs_why);
}

} // verus!
