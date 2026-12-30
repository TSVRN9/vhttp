//! RFC 9000 §4.2: of an open connection that holds no stream event and owes no frame, queued or not, the client can send on. What was
//! delivered is taken, so where nothing it sent is missing no stream lags, and a limit it used up was raised (`lemma_not_full`,
//! `lemma_window_not_full`, on `streams::spent`): only the largest limit there is stands.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::conn::conn_inv;
use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::conn_vocab::unfold::*;
use crate::frame::SpecFrame;
use crate::h3s_rest::lemma_handed;
use crate::reassembly::{lemma_contiguous_exists, lemma_contiguous_le, rfc_contiguous, rfc_received};
use crate::recv_stream::*;
use crate::api_spec::conn_marks::{conn_got, conn_out, st_got, st_out};
use crate::api_spec::ld_held::Claim;
use crate::conn::rxq_of;
use crate::rfc_close::{data_limit, got, got_next, stream_limit, streams_tied, used};
use crate::rfc_conn::{ends_of, frames_of, log_frames, no_stream_frame, q_tied, rx_of as rx_frames};
use crate::sent::RecFrame;
use crate::streams::{all_here, chunks_in, end_counted, frame_stream_id, lemma_data_room, lemma_data_told, lemma_stop_told, lemma_window_room, lemma_window_told, rst_in, Streams};
use wire::varint::VARINT_MAX;

verus! {

/// How many bytes of stream `x` the frames `fs` have in order.
pub open spec fn in_order(fs: Seq<SpecFrame>, x: u64) -> nat {
    rfc_contiguous(rfc_received(chunks_in(fs, x)))
}

/// With no event held, no stream lags whose bytes are all here: all that was delivered is taken (`lemma_handed`), and there is no gap.
pub proof fn lemma_none_lags(c0: SpecConn, c: SpecConn, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, c, fs),
        c.v_phase_spec() is Open,
        conn_inv(c),
        c.v_events_spec().len() == 0,
        c.streams.streams is Some,
    ensures
        ({
            let r = c.streams.streams->0.rx_spec(x);
            // a stream not over holds all the frames brought
            &&& !terminal(r.state) ==> rfc_contiguous(rfc_received(r.ins)) == in_order(fs, x) && in_order(fs, x) <= r.high
            &&& all_here(r) || counted(r) <= in_order(fs, x) ==> !lagging(r)
            &&& r.final_size is None && r.high <= in_order(fs, x) ==> !lagging(r)
        }),
{
    lemma_unfold_v_events_spec(c);
    assert(rx_run_one(c0, c, fs, x)) by {
        reveal(conn_rx_run);
    }
    lemma_fresh_part(x);
    let t = c.streams.streams->0;
    let r = conn_rx(c, x);
    let all = chunks_in(fs, x);
    assert(conn_rx(c0, x).ins + all =~= all);
    lemma_recv_inv(x, t.rx_window(x), t.rx_trace(x));
    assert(r == t.rx_spec(x));
    let m = rfc_received(r.ins);
    assert(!m.contains_key(r.high));
    lemma_contiguous_le(m, r.high);
    lemma_handed(c);
    assert(r.taken == r.events.len());
    assert(recv_queued(r) =~= Seq::<SpecStreamEvent>::empty());
    assert(data_of(recv_queued(r)) =~= Seq::<u8>::empty());
    assert(unpolled(r) == 0);
    if !terminal(r.state) {
        assert(r.ins == all);
    }
    if r.state is DataRecvd || r.state is DataRead {
        assert(counted(r) <= rfc_contiguous(m));
    }
}

/// The client has not used up the connection's credit, if nothing it sent is missing, unless there is no more to give.
pub proof fn lemma_not_full(c0: SpecConn, c: SpecConn, fs: Seq<SpecFrame>)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, c, fs),
        c.v_phase_spec() is Open,
        conn_inv(c),
        c.v_events_spec().len() == 0,
        c.streams.streams matches Some(t) && t.wf() && t.tx_clear() && t.init_max_data() > 0,
        forall|x: u64| all_here(#[trigger] c.streams.streams->0.rx_spec(x)) || counted(c.streams.streams->0.rx_spec(x)) <= in_order(fs, x),
    ensures
        ({
            let t = c.streams.streams->0;
            t.conn_credit() < t.conn_recv_spec().limit_spec() || t.conn_recv_spec().limit_spec() == VARINT_MAX
        }),
{
    let t = c.streams.streams->0;
    assert forall|x: u64| !lagging(#[trigger] t.rx_spec(x)) by {
        lemma_none_lags(c0, c, fs, x);
    }
    lemma_data_room(t);
}

/// Nor that of stream `x`, whose end is not known and which we did not stop, of all it sent that is here in order.
pub proof fn lemma_window_not_full(c0: SpecConn, c: SpecConn, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, c, fs),
        c.v_phase_spec() is Open,
        conn_inv(c),
        c.v_events_spec().len() == 0,
        c.streams.streams matches Some(t) && t.wf() && t.tx_clear() && t.rx_window(x) > 0 && t.rx_trace(x).len() > 0
            && t.rx_spec(x).stop is None && t.rx_spec(x).final_size is None,
    ensures
        ({
            let r = c.streams.streams->0.rx_spec(x);
            in_order(fs, x) < r.limit || r.limit >= VARINT_MAX
        }),
{
    let t = c.streams.streams->0;
    lemma_none_lags(c0, c, fs, x);
    lemma_recv_inv(x, t.rx_window(x), t.rx_trace(x));
    lemma_window_told(t, x);
    if t.rx_spec(x).high <= in_order(fs, x) {
        lemma_window_room(t, x);
    }
}

// =====================================================================================================================
// By the frames received and sent
// =====================================================================================================================

/// The frame `f` counts as sent, or was acknowledged (`ld_set::set_held` says where it is).
pub open spec fn says_told(c: SpecConn, f: RecFrame) -> bool {
    conn_out(c)(Claim::Is(f)) || conn_got(c)(Claim::Is(f))
}

/// An open connection that owes no frame, and judges frames by its logs.
pub open spec fn clear(c: SpecConn) -> bool {
    &&& c.v_phase_spec() is Open
    &&& conn_inv(c)
    &&& c.v_owed_clear()
    &&& q_tied(ends_of(c), rx_frames(c.rx_log), c.out_log, rxq_of(c))
}

/// Our transport parameters, the frames received, and those sent.
pub open spec fn logs(c: SpecConn) -> (crate::tp::SpecTp, Seq<SpecFrame>, Seq<SpecFrame>) {
    (ends_of(c).us, frames_of(rx_frames(c.rx_log)), log_frames(c.out_log))
}

pub proof fn lemma_tied(c: SpecConn)
    requires
        clear(c),
    ensures
        match c.streams.streams {
            Some(t) => t.wf() && t.tx_clear() && streams_tied(logs(c).0, logs(c).1, logs(c).2, t),
            None => no_stream_frame(logs(c).1) && no_stream_frame(logs(c).2),
        },
{
    lemma_unfold_v_owed_clear(c);
    reveal(q_tied);
    reveal(streams_tied);
    assert(rxq_of(c).streams == c.streams.streams);
}

/// With no frame of a stream, none was sent on.
proof fn lemma_none_got(g: Seq<SpecFrame>, id: u64)
    requires
        no_stream_frame(g),
    ensures
        got(g, id) == (0nat, None::<nat>),
        used(g) == 0,
    decreases g.len(),
{
    if g.len() > 0 {
        let q = g.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies !crate::streams::is_stream_layer_frame(#[trigger] q[i]) by {
            assert(q[i] == g[i]);
        }
        assert(!crate::streams::is_stream_layer_frame(g[g.len() - 1]));
        lemma_none_got(q, id);
        if let Some(x) = frame_stream_id(g.last()) {
            lemma_none_got(q, x);
        }
    }
}

/// A STOP_SENDING sent on a stream whose end is not known still counts as sent, or was acknowledged.
pub proof fn lemma_stop_stands(c: SpecConn, id: u64, i: int) -> (code: u64)
    requires
        clear(c),
        0 <= i < logs(c).2.len(),
        logs(c).2[i] matches SpecFrame::StopSending { stream_id, .. } && stream_id == id,
        got(logs(c).1, id).1 is None,
    ensures
        says_told(c, RecFrame::StopSending { id, code }),
{
    lemma_tied(c);
    let (p, g, s) = logs(c);
    let f = s[i];
    if c.streams.streams is None {
        assert(!crate::streams::is_stream_layer_frame(s[i]));
    }
    let t = c.streams.streams->0;
    reveal(streams_tied);
    assert((crate::recv_stream::counted(t.rx_spec(id)), t.rx_spec(id).final_size) == got(g, id));
    assert(end_counted(t, f)) by {
        assert(crate::streams::ends_counted(t, s));
    }
    assert(t.rx_spec(id).stop is Some) by {
        reveal(end_counted);
    }
    lemma_stop_told(t, id);
    let code = t.rx_spec(id).stop->0;
    let q = Claim::Is(RecFrame::StopSending { id, code });
    assert(st_out(c.streams.streams, q) || st_got(c.streams.streams, q));
    code
}

/// `lemma_not_full` by the frames: `fs` are those received, and of each stream they carry all bytes up to the largest offset, or a reset.
pub proof fn lemma_data_left(c0: SpecConn, c: SpecConn)
    requires
        clear(c),
        c0.streams.streams is None,
        conn_rx_run(c0, c, logs(c).1),
        c.streams.streams is Some ==> c.v_events_spec().len() == 0,
        logs(c).0.initial_max_data > 0,
        forall|x: u64| rst_in(logs(c).1, x) || #[trigger] got(logs(c).1, x).0 <= in_order(logs(c).1, x),
    ensures
        ({
            let (p, g, s) = logs(c);
            let m = data_limit(p, s);
            &&& used(g) < m || m == VARINT_MAX
            &&& m > p.initial_max_data ==> says_told(c, RecFrame::MaxData(m))
        }),
{
    lemma_tied(c);
    let (p, g, s) = logs(c);
    if c.streams.streams is None {
        lemma_none_got(g, 0);
        lemma_none_given(s, 0, p.initial_max_data, 0);
    } else {
        let t = c.streams.streams->0;
        reveal(streams_tied);
        assert forall|x: u64| all_here(#[trigger] t.rx_spec(x)) || counted(t.rx_spec(x)) <= in_order(g, x) by {
            assert((counted(t.rx_spec(x)), t.rx_spec(x).final_size) == got(g, x));
            if rst_in(g, x) {
                assert(all_here(t.rx_spec(x)));
            } else {
                assert(got(g, x).0 <= in_order(g, x));
            }
        }
        lemma_not_full(c0, c, g);
        lemma_data_told(t);
        let q = Claim::Is(RecFrame::MaxData(data_limit(p, s)));
        assert(t.marks_spec().has(q) ==> st_out(c.streams.streams, q) || st_got(c.streams.streams, q));
    }
}

/// With no frame of a stream sent, the limits are the first.
proof fn lemma_none_given(s: Seq<SpecFrame>, id: u64, m: u64, n: nat)
    requires
        no_stream_frame(s),
    ensures
        crate::streams::max_data_after(m, s) == m,
        crate::streams::max_stream_data_after(id, n, s) == n,
    decreases s.len(),
{
    if s.len() > 0 {
        let q = s.drop_last();
        assert forall|i: int| 0 <= i < q.len() implies !crate::streams::is_stream_layer_frame(#[trigger] q[i]) by {
            assert(q[i] == s[i]);
        }
        assert(!crate::streams::is_stream_layer_frame(s[s.len() - 1]));
        lemma_none_given(q, id, m, n);
    }
}

/// And `lemma_window_not_full`: of a stream the client sent on and did not end, unless we asked it to stop, which it was told.
pub proof fn lemma_window_left(c0: SpecConn, c: SpecConn, x: u64) -> (code: Option<u64>)
    requires
        clear(c),
        c0.streams.streams is None,
        conn_rx_run(c0, c, logs(c).1),
        c.streams.streams is Some ==> c.v_events_spec().len() == 0,
        x % 2 == 0,
        (if x % 4 == 0 { logs(c).0.initial_max_stream_data_bidi_remote } else { logs(c).0.initial_max_stream_data_uni }) > 0,
        got(logs(c).1, x).0 > 0,
        got(logs(c).1, x).1 is None,
    ensures
        ({
            let (p, g, s) = logs(c);
            let m = stream_limit(p, s, x);
            match code {
                Some(e) => says_told(c, RecFrame::StopSending { id: x, code: e }),
                None => {
                    &&& in_order(g, x) < m || m >= VARINT_MAX
                    &&& m > (if x % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni }) ==> m <= u64::MAX && says_told(
                        c,
                        RecFrame::MaxStreamData { id: x, max: m as u64 },
                    )
                },
            }
        }),
{
    lemma_tied(c);
    let (p, g, s) = logs(c);
    if c.streams.streams is None {
        lemma_none_got(g, x);
    }
    let t = c.streams.streams->0;
    let st = c.streams.streams;
    reveal(streams_tied);
    let r = t.rx_spec(x);
    assert((counted(r), r.final_size) == got(g, x));
    assert(t.rx_window(x) > 0);
    if r.stop is Some {
        lemma_stop_told(t, x);
        let q = Claim::Is(RecFrame::StopSending { id: x, code: r.stop->0 });
        assert(st_out(st, q) || st_got(st, q));
        r.stop
    } else {
        assert(t.rx_trace(x).len() > 0) by {
            if t.rx_trace(x).len() == 0 {
                assert(r == recv_init(t.rx_window(x)));
            }
        }
        lemma_window_not_full(c0, c, g, x);
        lemma_window_told(t, x);
        let q = Claim::Is(RecFrame::MaxStreamData { id: x, max: r.limit as u64 });
        assert(t.marks_spec().has(q) ==> st_out(st, q) || st_got(st, q));
        None
    }
}

} // verus!
