//! Why each RESET_STREAM was sent, from `accept` to now (RFC 9000 §3.5, RFC 9114 §4.1, §4.1.1): in terms of the frames the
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
use crate::h3s_resets::{carries, resets_held};
#[cfg(verus_keep_ghost)]
use crate::h3s_rxall::rx_over;
#[cfg(verus_keep_ghost)]
use crate::h3s_rxrun::lemma_prefix_later;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::{h3s_why, reset_why, why_one, why_trace};
#[cfg(verus_keep_ghost)]
use crate::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{data_of, lemma_recv_inv};
#[cfg(verus_keep_ghost)]
use crate::streams::{chunks_in, fin_in, frame_set, rst_in};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::{rfc_h3_abort, RfcH3Trace};
use h3::codes::{H3_REQUEST_CANCELLED, H3_REQUEST_INCOMPLETE};
#[cfg(verus_keep_ghost)]
use h3::req_head::rfc_request_head;

verus! {

/// Request stream `x` may be reset with `c` for its first `n` bytes in the STREAM frames of `fs` (`fin`: a FIN ends them
/// there), after the GOAWAYs `gs`:
/// - they are a request RFC 9114 has us abort, or a GOAWAY excluded it (`rfc_h3_abort`);
/// - or the client reset the stream before its request was whole, or once the application had it;
/// - or they carry a request the application was given, whose response was refused (ruling REJ-R1).
pub open spec fn bytes_why(fs: Seq<SpecFrame>, gs: Seq<u64>, x: u64, c: u64, n: nat, fin: bool) -> bool {
    let m = rfc_received(chunks_in(fs, x));
    let b = rfc_prefix(m, n);
    &&& n <= rfc_contiguous(m)
    &&& fin ==> fin_in(fs, x, n)
    &&& {
        ||| rfc_h3_abort(RfcH3Trace { req: Map::empty().insert(x, b), uni: Map::empty(), goaways: gs }, x, fin, c)
        ||| rst_in(fs, x) && (c == H3_REQUEST_INCOMPLETE || c == H3_REQUEST_CANCELLED)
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
/// sent: the client's STOP_SENDING with that code, or its request (`bytes_why`).
pub open spec fn reset_reason(fs: Seq<SpecFrame>, gs: Seq<u64>, x: u64, c: u64) -> bool {
    ||| frame_set(fs).contains(SpecFrame::StopSending { stream_id: x, error_code: c })
    ||| x % 4 == 0 && exists|n: nat, fin: bool| #[trigger] bytes_why(fs, gs, x, c, n, fin)
}

/// `reset_reason` of every RESET_STREAM the connection has sent, while it is open.
#[verifier::opaque]
pub open spec fn resets_reasoned(v: SpecH3Server, fs: Seq<SpecFrame>) -> bool {
    v.conn.v_phase_spec() is Open ==> forall|m: int, f: SpecFrame|
        0 <= m < v.conn.v_out_log().len() && #[trigger] carries(v.conn.v_out_log()[m], f) ==> (f matches SpecFrame::ResetStream {
            stream_id,
            error_code,
            ..
        } ==> reset_reason(fs, v.h3.v_goaways(), stream_id, error_code))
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
        assert forall|m: int, f: SpecFrame| 0 <= m < l.len() && #[trigger] carries(l[m], f) implies (f matches SpecFrame::ResetStream {
            stream_id,
            error_code,
            ..
        } ==> reset_reason(fs, v.h3.v_goaways(), stream_id, error_code)) by {
            if let SpecFrame::ResetStream { stream_id: x, error_code: c, .. } = f {
                assert(v.conn.streams.streams is Some);
                assert(v.conn.streams.streams->0.reset_code(x) == Some(c));
                lemma_one_why(c0, v, fs, x, c);
            }
        }
    }
}

/// `lemma_run_why` of stream `x`, on record as reset with `c`.
proof fn lemma_one_why(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64, c: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_held_ok(v),
        v.conn.streams.streams is Some,
        v.conn.streams.streams->0.reset_code(x) == Some(c),
    ensures
        reset_reason(fs, v.h3.v_goaways(), x, c),
{
    assert(rx_run_one(c0, v.conn, fs, x)) by {
        reveal(conn_rx_run);
    }
    let s = v.conn.streams.streams->0;
    let gs = v.h3.v_goaways();
    if s.reset_ours(x) {
        assert(why_one(s, gs, x)) by {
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
        assert(bytes_why(fs, gs, x, c, n, fin));
    }
}

} // verus!
