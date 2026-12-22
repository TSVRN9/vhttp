//! RESET_STREAM over a connection's life (RFC 9000 §3.3, §13.3), read off the datagrams it sent (`v_out_log`): once a stream's
//! RESET_STREAM went out, no STREAM or STREAM_DATA_BLOCKED frame of that stream does, and every RESET_STREAM sent again has
//! the same code. An invariant of the glue (`resets_ok`): the streams remember every reset (`Streams::reset_code`), and
//! every frame sent is one they allow (`frame_written`). Proof only.
#[allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_step::{conn_step_poll_stream_events, conn_step_poll_transmit, conn_step_stream_release};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::{lemma_unfold_v_out_log, lemma_unfold_v_phase_spec, lemma_unfold_v_streams_view};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::v_transmit_ok;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_hist_step, conn_no_revival};
use crate::datagram::SpecOutDatagram;
use crate::frame::SpecFrame;
use crate::recv_stream::StreamEvent;
#[cfg(verus_keep_ghost)]
use crate::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use crate::streams::{codes_kept, frame_written, hist_step};

verus! {

/// Datagram `d` carries frame `f`.
pub open spec fn carries(d: SpecOutDatagram, f: SpecFrame) -> bool {
    exists|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j] == f
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send a STREAM or
//# STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
//# any terminal state -- that is, after sending a RESET_STREAM frame.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# The content of a RESET_STREAM frame MUST NOT change when it is
//# sent again.
/// What `f`, if a RESET_STREAM, allows of a frame `g` sent with it or later: nothing of that stream but the same reset.
pub open spec fn reset_then(f: SpecFrame, g: SpecFrame) -> bool {
    f matches SpecFrame::ResetStream { stream_id: x, error_code: c, .. } ==> match g {
        SpecFrame::Stream { stream_id, .. } => stream_id != x,
        SpecFrame::StreamDataBlocked { stream_id, .. } => stream_id != x,
        SpecFrame::ResetStream { stream_id, error_code, .. } => stream_id == x ==> error_code == c,
        _ => true,
    }
}

/// `reset_then` over the datagrams `log`, in the order they were sent.
#[verifier::opaque]
pub open spec fn resets_final(log: Seq<SpecOutDatagram>) -> bool {
    forall|m: int, n: int, f: SpecFrame, g: SpecFrame|
        0 <= m <= n < log.len() && #[trigger] carries(log[m], f) && #[trigger] carries(log[n], g) ==> reset_then(f, g)
}

/// Every RESET_STREAM in `log` is of a stream the connection has on record as reset with that code, while it has streams;
/// an open connection that has none yet sent none.
#[verifier::opaque]
pub open spec fn resets_held(c: SpecConn, log: Seq<SpecOutDatagram>) -> bool {
    forall|m: int, f: SpecFrame|
        0 <= m < log.len() && #[trigger] carries(log[m], f) ==> (f matches SpecFrame::ResetStream { stream_id, error_code, .. } ==> match c.streams.streams {
            Some(s) => s.reset_code(stream_id) == Some(error_code),
            None => !(c.v_phase_spec() is Open),
        })
}

/// The glue's invariant of the RESET_STREAM frames its connection sent.
pub open spec fn resets_ok(c: SpecConn) -> bool {
    resets_final(c.v_out_log()) && resets_held(c, c.v_out_log())
}

/// An op that sent nothing, or one datagram of frames the streams allow.
pub open spec fn log_said(c0: SpecConn, c1: SpecConn) -> bool {
    ||| c1.v_out_log() == c0.v_out_log()
    ||| exists|d: SpecOutDatagram| c1.v_out_log() == #[trigger] c0.v_out_log().push(d) && dgram_written(c0, d)
}

pub open spec fn dgram_written(c: SpecConn, d: SpecOutDatagram) -> bool {
    forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> frame_written(c.streams.streams, #[trigger] d.packets[i].frames[j])
}

proof fn lemma_carried(c: SpecConn, d: SpecOutDatagram, f: SpecFrame)
    requires
        dgram_written(c, d),
        carries(d, f),
    ensures
        frame_written(c.streams.streams, f),
{
}

/// Every connection op keeps `resets_ok`.
pub proof fn lemma_resets_step(c0: SpecConn, c1: SpecConn, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>)
    requires
        resets_ok(c0),
        conn_hist_step(c0, c1, src, w),
        conn_no_revival(c0, c1),
        log_said(c0, c1),
    ensures
        resets_ok(c1),
{
    let (l0, l1) = (c0.v_out_log(), c1.v_out_log());
    reveal(resets_held);
    reveal(hist_step);
    let sent = l1 != l0;
    let d = if sent {
        choose|d: SpecOutDatagram| l1 == #[trigger] l0.push(d) && dgram_written(c0, d)
    } else {
        arbitrary()
    };
    assert forall|m: int, f: SpecFrame| 0 <= m < l1.len() && #[trigger] carries(l1[m], f) implies (f matches SpecFrame::ResetStream {
        stream_id,
        error_code,
        ..
    } ==> match c1.streams.streams {
        Some(s) => s.reset_code(stream_id) == Some(error_code),
        None => !(c1.v_phase_spec() is Open),
    }) by {
        if m < l0.len() {
            assert(carries(l0[m], f));
        } else {
            assert(l1[m] == d);
            lemma_carried(c0, d, f);
        }
        if let SpecFrame::ResetStream { stream_id, .. } = f {
            if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
                assert(s1.reset_code(stream_id) == s0.reset_code(stream_id));
            }
        }
    }
    if sent {
        reveal(resets_final);
        assert forall|m: int, n: int, f: SpecFrame, g: SpecFrame|
            0 <= m <= n < l1.len() && #[trigger] carries(l1[m], f) && #[trigger] carries(l1[n], g) implies reset_then(f, g) by {
            if n < l0.len() {
                assert(carries(l0[m], f) && carries(l0[n], g));
            } else {
                assert(l1[n] == d);
                lemma_carried(c0, d, g);
                if m < l0.len() {
                    assert(carries(l0[m], f));
                } else {
                    lemma_carried(c0, d, f);
                }
            }
        }
    }
}

/// An op outside the packet paths (a release, a poll of the events, one that leaves the streams alone).
pub proof fn lemma_resets_kept(c0: SpecConn, c1: SpecConn)
    requires
        resets_ok(c0),
        c1.v_out_log() == c0.v_out_log(),
        c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open,
        match (c0.streams.streams, c1.streams.streams) {
            (Some(s0), Some(s1)) => s1 == s0 || hist_step(s0, s1, ISet::empty(), None),
            (None, None) => true,
            _ => false,
        },
    ensures
        resets_ok(c1),
{
    reveal(resets_held);
    reveal(hist_step);
    let l = c0.v_out_log();
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(codes_kept(s0, s1));
        assert forall|m: int, f: SpecFrame| 0 <= m < l.len() && #[trigger] carries(l[m], f) implies (f matches SpecFrame::ResetStream {
            stream_id,
            error_code,
            ..
        } ==> s1.reset_code(stream_id) == Some(error_code)) by {
            if let SpecFrame::ResetStream { stream_id, .. } = f {
                assert(s1.reset_code(stream_id) == s0.reset_code(stream_id));
            }
        }
    }
}

/// A stream's release.
pub proof fn lemma_resets_release(c0: SpecConn, c1: SpecConn, id: u64)
    requires
        resets_ok(c0),
        conn_step_stream_release(c0, c1, id),
    ensures
        resets_ok(c1),
{
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
    lemma_unfold_v_out_log(c0);
    lemma_unfold_v_out_log(c1);
    lemma_resets_kept(c0, c1);
}

/// The poll of the held events.
pub proof fn lemma_resets_poll(c0: SpecConn, c1: SpecConn, out: Seq<StreamEvent>)
    requires
        resets_ok(c0),
        conn_step_poll_stream_events(c0, c1, Seq::empty(), out),
    ensures
        resets_ok(c1),
{
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
    lemma_unfold_v_out_log(c0);
    lemma_unfold_v_out_log(c1);
    lemma_resets_kept(c0, c1);
}

/// A send: one datagram of frames the streams allow (`frame_written`), or none.
pub proof fn lemma_resets_sent(c0: SpecConn, c1: SpecConn, now: u64, r: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(c0, c1, now, r),
    ensures
        log_said(c0, c1),
{
    lemma_unfold_v_streams_view(c0);
    if let Some(d) = r {
        assert(v_transmit_ok(c0, c1, d));
        assert(dgram_written(c0, d));
        assert(c1.v_out_log() == c0.v_out_log().push(d));
    }
}

/// A connection that sent nothing.
pub proof fn lemma_resets_init(c: SpecConn)
    requires
        c.v_out_log().len() == 0,
    ensures
        resets_ok(c),
{
    reveal(resets_final);
    reveal(resets_held);
}

} // verus!
