//! Why each RESET_STREAM and STOP_SENDING was sent, by what HTTP/3 had read (RFC 9114 §4.1, §4.1.1): `h3s_whyrun.rs` has the reason in the
//! bytes the transport had delivered, and HTTP/3 has every stream event the transport made between two calls. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]
use crate::h3s_resets::{abort_held, carries, resets_held};
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::{h3s_read, rx_fed, rx_over};
#[cfg(verus_keep_ghost)]
use crate::h3s_rxrun::lemma_prefix_later;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::{h3s_why, read_some, reset_why, stop_why, why_one, why_trace};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
#[cfg(verus_keep_ghost)]
use crate::h3s_whyrun::bytes_why;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{event_views, SpecStreamEvent};
#[cfg(verus_keep_ghost)]
use crate::streams::rx_of;
#[cfg(verus_keep_ghost)]
use crate::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{data_of, lemma_recv_inv};
#[cfg(verus_keep_ghost)]
use crate::streams::{chunks_in, fin_in, frame_set, rst_in};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::{rfc_h3_abort, tight, RfcH3Trace};
use h3::codes::{H3_NO_ERROR, H3_REQUEST_CANCELLED, H3_REQUEST_INCOMPLETE, H3_REQUEST_REJECTED};
#[cfg(verus_keep_ghost)]
use h3::req_head::rfc_request_head;

verus! {

/// What HTTP/3 of `v` read of request stream `x`, some of its bytes or its end, may abort it with `c`.
pub open spec fn read_why(v: SpecH3Server, fs: Seq<SpecFrame>, x: u64, c: u64) -> bool {
    let (n, fin) = h3s_read(v, x);
    x % 4 == 0 && (n > 0 || fin) && bytes_why(fs, v.h3.v_goaways(), x, c, n, fin)
}

/// A request is cancelled only for a response that was refused.
pub open spec fn cancel_why(v: SpecH3Server, x: u64, c: u64) -> bool {
    c == H3_REQUEST_CANCELLED ==> v.refused.contains_key(x) && crate::h3_server_api::refusal_ok(v.h3.v_peer_max_field_section(), v.refused[x])
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// Of the codes we may stop reading request `x` with, one we may give up its answer with (`h3s_why::reset_why`): not H3_NO_ERROR, and
/// H3_REQUEST_REJECTED only if the client's limit has no room for an answer of h3's own, or a GOAWAY excluded the request.
pub open spec fn gives_up(v: SpecH3Server, x: u64, c: u64) -> bool {
    &&& c != H3_NO_ERROR
    &&& c == H3_REQUEST_REJECTED ==> tight(v.h3.v_peer_max_field_section()) || v.h3.v_goaways().len() > 0 && x >= v.h3.v_goaways().last()
}

/// `f`, if a RESET_STREAM or a STOP_SENDING, has its reason in the frames `fs` and what HTTP/3 read of them.
pub open spec fn heard_reason(v: SpecH3Server, fs: Seq<SpecFrame>, f: SpecFrame) -> bool {
    match f {
        SpecFrame::ResetStream { stream_id: x, error_code: c, .. } => {
            // RFC 9000 §3.5: the client's code, but for H3_REQUEST_REJECTED (`send_stream::echo_code`)
            ||| crate::streams::stop_echoed(frame_set(fs), x, c)
            ||| x % 4 == 0 && rst_in(fs, x) && (c == H3_REQUEST_INCOMPLETE || c == H3_REQUEST_CANCELLED)
            ||| read_why(v, fs, x, c) && cancel_why(v, x, c) && gives_up(v, x, c)
        },
        SpecFrame::StopSending { stream_id: x, error_code: c } => read_why(v, fs, x, c) && cancel_why(v, x, c) && h3s_read(v, x).0 > 0,
        _ => true,
    }
}

/// Of every one the open connection has sent.
#[verifier::opaque]
pub open spec fn resets_heard(v: SpecH3Server, fs: Seq<SpecFrame>) -> bool {
    v.conn.v_phase_spec() is Open ==> forall|m: int, f: SpecFrame|
        0 <= m < v.conn.v_out_log().len() && #[trigger] carries(v.conn.v_out_log()[m], f) ==> heard_reason(v, fs, f)
}

/// The frames `fs` carry nothing of any stream.
pub open spec fn no_bytes(fs: Seq<SpecFrame>) -> bool {
    forall|x: u64| (#[trigger] chunks_in(fs, x)).len() == 0 && !fin_in(fs, x, 0)
}

/// `c0` had no streams (`accept`), the connection has since taken the frames `fs`, and HTTP/3 has all the streams made of them.
pub proof fn lemma_run_heard(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        h3s_held_ok(v),
        v.conn.v_events_spec().len() == 0 || no_bytes(fs),
    ensures
        resets_heard(v, fs),
{
    reveal(resets_heard);
    reveal(resets_held);
    let l = v.conn.v_out_log();
    if v.conn.v_phase_spec() is Open {
        assert forall|m: int, f: SpecFrame| 0 <= m < l.len() && #[trigger] carries(l[m], f) implies heard_reason(v, fs, f) by {
            assert(abort_held(v.conn, f));
            if let SpecFrame::ResetStream { stream_id: x, .. } = f {
                lemma_one_heard(c0, v, fs, x);
            }
            if let SpecFrame::StopSending { stream_id: x, .. } = f {
                lemma_one_heard(c0, v, fs, x);
            }
        }
    }
}

/// A connection that has no streams yet sent neither.
pub proof fn lemma_none_heard(v: SpecH3Server, fs: Seq<SpecFrame>)
    requires
        h3s_held_ok(v),
        v.conn.streams.streams is None || !(v.conn.v_phase_spec() is Open),
    ensures
        resets_heard(v, fs),
{
    reveal(resets_heard);
    reveal(resets_held);
    let l = v.conn.v_out_log();
    if v.conn.v_phase_spec() is Open {
        assert forall|m: int, f: SpecFrame| 0 <= m < l.len() && #[trigger] carries(l[m], f) implies heard_reason(v, fs, f) by {
            assert(abort_held(v.conn, f));
        }
    }
}

/// With no event left to be fed, what h3 read of a stream is what its events give (split from `lemma_one_heard` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_fed_all(v: SpecH3Server, x: u64)
    requires
        v.conn.v_events_spec().len() == 0,
        v.conn.streams.streams is Some,
    ensures
        h3s_read(v, x) == (data_of(v.conn.streams.streams->0.rx_spec(x).events).len(), crate::h3s_rxall::rx_fin(v.conn.streams.streams->0.rx_spec(x).events)),
{
    let s = v.conn.streams.streams->0;
    let e = s.rx_spec(x).events;
    lemma_unfold_v_events_spec(v.conn);
    let z = Seq::<SpecStreamEvent>::empty();
    assert(rx_of(z, x) =~= z);
    assert(event_views(v.conn.streams.events) =~= z);
    assert(rx_fed(v.conn, s, z, x) =~= e);
}

/// `lemma_run_heard` of stream `x`: the reset and the stop on record.
#[verifier::spinoff_prover]
proof fn lemma_one_heard(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_held_ok(v),
        v.conn.v_events_spec().len() == 0 || no_bytes(fs),
        v.conn.streams.streams is Some,
    ensures
        v.conn.streams.streams->0.reset_code(x) matches Some(c) ==> heard_reason(v, fs, SpecFrame::ResetStream { stream_id: x, error_code: c, final_size: 0 }),
        v.conn.streams.streams->0.rx_spec(x).stop matches Some(c) ==> read_why(v, fs, x, c) && cancel_why(v, x, c) && h3s_read(v, x).0 > 0,
{
    assert(rx_run_one(c0, v.conn, fs, x)) by {
        reveal(conn_rx_run);
    }
    let s = v.conn.streams.streams->0;
    let gs = v.h3.v_goaways();
    let g = crate::h3s_why::grounds(v.h3, v.refused);
    assert(!v.h3.v_closed());
    if s.reset_ours(x) || s.rx_spec(x).stop is Some {
        assert(why_one(s, g, x)) by {
            reveal(h3s_why);
        }
        lemma_fresh_part(x);
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
        let r = s.rx_spec(x);
        let e = r.events;
        let all = chunks_in(fs, x);
        assert(conn_rx(c0, x).ins + all =~= all);
        let n = r.delivered;
        lemma_prefix_later(r.ins, all, n);
        let b = rfc_prefix(rfc_received(all), n);
        assert(data_of(e) == b);
        let fin = rx_over(e) && e.last() is Data;
        assert(why_trace(e, gs, x).req == Map::<u64, Seq<u8>>::empty().insert(x, b));
        assert(s.reset_ours(x) && stop_why(e, g, x, s.reset_code(x)->0) ==> bytes_why(fs, gs, x, s.reset_code(x)->0, n, fin));
        assert(s.rx_spec(x).stop is Some ==> bytes_why(fs, gs, x, s.rx_spec(x).stop->0, n, fin));
        if read_some(e) {
            assert(b.len() == n);
            if no_bytes(fs) {
                let m = rfc_received(all);
                assert(all =~= Seq::<(nat, Seq<u8>)>::empty());
                assert(!m.contains_key(0));
                crate::reassembly::lemma_contiguous_le(m, 0);
                assert(n == 0 && fin);
                assert(fin_in(fs, x, 0));
                assert(false);
            }
            lemma_fed_all(v, x);
        }
    }
}

} // verus!
