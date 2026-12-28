//! Why each RESET_STREAM and STOP_SENDING was sent, from `accept` to now (RFC 9000 §3.5, RFC 9114 §4.1, §4.1.1): in terms of the frames the
//! connection took and the GOAWAYs h3 sent (`lemma_run_why`), from the glue's invariant (`crate::h3s_why`) and what the
//! streams took of the frames (`conn_rx_run`). Proof only.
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
use crate::h3s_rxall::rx_over;
#[cfg(verus_keep_ghost)]
use crate::h3s_rxrun::lemma_prefix_later;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::{h3s_why, reset_why, stop_why, why_one, why_trace};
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

/// Request stream `x` may be aborted with `c` for its first `n` bytes in the STREAM frames of `fs` (`fin`: a FIN ends them
/// there), after the GOAWAYs `gs`:
/// - they are a request RFC 9114 has us abort, or a GOAWAY excluded it (`rfc_h3_abort`);
/// - or they carry a request the application was given, whose response was refused (ruling REJ-R1).
pub open spec fn bytes_why(fs: Seq<SpecFrame>, gs: Seq<u64>, x: u64, c: u64, n: nat, fin: bool) -> bool {
    let m = rfc_received(chunks_in(fs, x));
    let b = rfc_prefix(m, n);
    &&& n <= rfc_contiguous(m)
    &&& fin ==> fin_in(fs, x, n)
    &&& {
        ||| rfc_h3_abort(RfcH3Trace { req: Map::empty().insert(x, b), uni: Map::empty(), goaways: gs }, x, fin, c)
        ||| c == H3_REQUEST_CANCELLED && rfc_request_head(b) is Some
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# An endpoint that receives a STOP_SENDING frame MUST send a
//# RESET_STREAM frame if the stream is in the "Ready" or "Send" state.
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# An endpoint SHOULD copy the error code from the STOP_SENDING frame to
//# the RESET_STREAM frame it sends, but it can use any application error
//# code.
/// A RESET_STREAM of stream `x` with code `c` has a reason in the frames `fs` the connection took and the GOAWAYs `gs` h3
/// sent: the client's STOP_SENDING with that code, its own reset of the stream (before its request was whole, or once the
/// application had it), or its request (`bytes_why`). H3_NO_ERROR is no code to give up a response with; and H3_REQUEST_REJECTED
/// says a GOAWAY excluded the request, or that the client's limit (`tight`) has no room for h3's own answer to it (RFC 9110 §5.4).
pub open spec fn reset_reason(fs: Seq<SpecFrame>, gs: Seq<u64>, tight: bool, x: u64, c: u64) -> bool {
    ||| frame_set(fs).contains(SpecFrame::StopSending { stream_id: x, error_code: c })
    ||| x % 4 == 0 && rst_in(fs, x) && (c == H3_REQUEST_INCOMPLETE || c == H3_REQUEST_CANCELLED)
    ||| {
        &&& stop_reason(fs, gs, x, c)
        &&& c != H3_NO_ERROR
        &&& c == H3_REQUEST_REJECTED ==> tight || gs.len() > 0 && x >= gs.last()
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Implementations SHOULD cancel requests by abruptly terminating any
//# directions of a stream that are still open.
/// A STOP_SENDING of stream `x` with code `c` has a reason in the same: the client's request.
pub open spec fn stop_reason(fs: Seq<SpecFrame>, gs: Seq<u64>, x: u64, c: u64) -> bool {
    x % 4 == 0 && exists|n: nat, fin: bool| #[trigger] bytes_why(fs, gs, x, c, n, fin)
}

/// `f`, if a RESET_STREAM or a STOP_SENDING, has its reason.
pub open spec fn abort_reason(fs: Seq<SpecFrame>, gs: Seq<u64>, tight: bool, f: SpecFrame) -> bool {
    match f {
        SpecFrame::ResetStream { stream_id, error_code, .. } => reset_reason(fs, gs, tight, stream_id, error_code),
        SpecFrame::StopSending { stream_id, error_code } => stop_reason(fs, gs, stream_id, error_code),
        _ => true,
    }
}

/// `abort_reason` of every RESET_STREAM and STOP_SENDING the connection has sent, while it is open.
#[verifier::opaque]
pub open spec fn resets_reasoned(v: SpecH3Server, fs: Seq<SpecFrame>) -> bool {
    v.conn.v_phase_spec() is Open ==> forall|m: int, f: SpecFrame|
        0 <= m < v.conn.v_out_log().len() && #[trigger] carries(v.conn.v_out_log()[m], f) ==> abort_reason(fs, v.h3.v_goaways(), tight(v.h3.v_peer_max_field_section()), f)
}

/// `c0` had no streams (`accept`), and the connection has since taken the frames `fs`.
pub proof fn lemma_run_why(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        h3s_held_ok(v),
    ensures
        resets_reasoned(v, fs),
{
    reveal(resets_reasoned);
    reveal(resets_held);
    let l = v.conn.v_out_log();
    if v.conn.v_phase_spec() is Open {
        assert forall|m: int, f: SpecFrame| 0 <= m < l.len() && #[trigger] carries(l[m], f) implies abort_reason(fs, v.h3.v_goaways(), tight(v.h3.v_peer_max_field_section()), f) by {
            assert(abort_held(v.conn, f));
            if let SpecFrame::ResetStream { stream_id: x, error_code: c, .. } = f {
                assert(v.conn.streams.streams is Some);
                assert(v.conn.streams.streams->0.reset_code(x) == Some(c));
                lemma_one_why(c0, v, fs, x);
            }
            if let SpecFrame::StopSending { stream_id: x, .. } = f {
                assert(v.conn.streams.streams is Some);
                lemma_one_why(c0, v, fs, x);
            }
        }
    }
}

/// `lemma_run_why` of stream `x`: the reset and the stop on record.
proof fn lemma_one_why(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_held_ok(v),
        v.conn.streams.streams is Some,
    ensures
        v.conn.streams.streams->0.reset_code(x) matches Some(c) ==> reset_reason(fs, v.h3.v_goaways(), tight(v.h3.v_peer_max_field_section()), x, c),
        v.conn.streams.streams->0.rx_spec(x).stop matches Some(c) ==> stop_reason(fs, v.h3.v_goaways(), x, c),
{
    assert(rx_run_one(c0, v.conn, fs, x)) by {
        reveal(conn_rx_run);
    }
    let s = v.conn.streams.streams->0;
    let gs = v.h3.v_goaways();
    let g = crate::h3s_why::grounds(v.h3, v.refused);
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
    }
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-5.4
//# A server that receives a request header field line, field value, or set of fields larger than it wishes to
//# process MUST respond with an appropriate 4xx (Client Error) status code.
/// The old clause took both: h3's answer to such a head given up with H3_NO_ERROR, and with H3_REQUEST_REJECTED although the client's SETTINGS allow it.
pub proof fn lemma_reset_reason_rejects(fs: Seq<SpecFrame>, gs: Seq<u64>, x: u64)
    requires
        !frame_set(fs).contains(SpecFrame::StopSending { stream_id: x, error_code: H3_NO_ERROR }),
        !frame_set(fs).contains(SpecFrame::StopSending { stream_id: x, error_code: H3_REQUEST_REJECTED }),
        gs.len() == 0 || x < gs.last(),
    ensures
        !reset_reason(fs, gs, false, x, H3_NO_ERROR),
        !reset_reason(fs, gs, false, x, H3_REQUEST_REJECTED),
{
}

} // verus!
