//! RESET_STREAM over a connection's life (RFC 9000 §3.3, §13.3), read off the datagrams it sent (`v_out_log`): once a stream's
//! RESET_STREAM went out, no STREAM or STREAM_DATA_BLOCKED frame of that stream does, and every RESET_STREAM sent again has
//! the same code, and its Final Size is the most sent on the stream (`resets_sized`). An invariant of the glue (`resets_ok`): the streams remember every reset (`Streams::reset_code`), and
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
use crate::conn::{conn_hist_by, conn_hist_sent, conn_hist_step, conn_no_revival};
use crate::datagram::SpecOutDatagram;
use crate::frame::SpecFrame;
use crate::recv_stream::StreamEvent;
#[cfg(verus_keep_ghost)]
use crate::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use crate::h3s_why::{h3s_why, lemma_why_same};
#[cfg(verus_keep_ghost)]
use crate::streams::{codes_kept, ends_at, frame_held, frame_set, frame_written, hist_by, hist_core, hist_step, lemma_frame_set_empty, top_moved, tops_at, tx_data, Streams};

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

/// `f`, if a RESET_STREAM or a STOP_SENDING, is of a stream the connection has on record as reset or stopped with that
/// code, while it has streams.
pub open spec fn abort_held(c: SpecConn, f: SpecFrame) -> bool {
    match f {
        SpecFrame::ResetStream { stream_id, error_code, .. } => match c.streams.streams {
            Some(s) => s.reset_code(stream_id) == Some(error_code),
            None => !(c.v_phase_spec() is Open),
        },
        SpecFrame::StopSending { stream_id, error_code } => match c.streams.streams {
            Some(s) => s.rx_spec(stream_id).stop == Some(error_code),
            None => !(c.v_phase_spec() is Open),
        },
        _ => true,
    }
}

/// `abort_held` of every frame in `log`: an open connection that has no streams yet sent neither.
#[verifier::opaque]
pub open spec fn resets_held(c: SpecConn, log: Seq<SpecOutDatagram>) -> bool {
    forall|m: int, f: SpecFrame|
        0 <= m < log.len() && #[trigger] carries(log[m], f) ==> abort_held(c, f)
}

/// The STREAM frames of stream `x` in `log` end at or before `e`.
pub open spec fn ends_within(log: Seq<SpecOutDatagram>, x: u64, e: nat) -> bool {
    forall|m: int, f: SpecFrame|
        0 <= m < log.len() && #[trigger] carries(log[m], f) ==> (f matches SpecFrame::Stream { stream_id, offset, data, .. } ==> stream_id == x
            ==> offset + data.len() <= e)
}

/// `e` is the most sent on stream `x` in `log`: every STREAM frame of `x` ends at or before `e`, and one ends there unless
/// `e` is 0.
#[verifier::opaque]
pub open spec fn most_sent(log: Seq<SpecOutDatagram>, x: u64, e: u64) -> bool {
    &&& ends_within(log, x, e as nat)
    &&& e == 0 || exists|m: int, f: SpecFrame| 0 <= m < log.len() && #[trigger] carries(log[m], f) && ends_at(f, x, e)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# More
//# generally, this is one higher than the offset of the byte with the
//# largest offset sent on the stream, or zero if no bytes were sent.
/// Every RESET_STREAM in `log` names as Final Size the most sent on its stream, over all of `log`: what was sent before it,
/// and nothing sent later goes past it.
#[verifier::opaque]
pub open spec fn resets_sized(log: Seq<SpecOutDatagram>) -> bool {
    forall|m: int, f: SpecFrame|
        0 <= m < log.len() && #[trigger] carries(log[m], f) ==> (f matches SpecFrame::ResetStream { stream_id, final_size, .. }
            ==> most_sent(log, stream_id, final_size))
}

/// What the streams `s` remember of stream `x`'s STREAM frames in `log`: all of written bytes, and while its sending part
/// is there, how far they went.
pub open spec fn top_held(s: Streams, log: Seq<SpecOutDatagram>, x: u64) -> bool {
    &&& ends_within(log, x, s.wrote(x).len())
    &&& s.tx_part(x) matches Some(q) ==> most_sent(log, x, q.sent_end_spec())
}

/// `top_held` of every stream, while the connection has streams; an open connection that has none yet sent no STREAM frame.
#[verifier::opaque]
pub open spec fn tops_held(c: SpecConn, log: Seq<SpecOutDatagram>) -> bool {
    match c.streams.streams {
        Some(s) => forall|x: u64| #[trigger] top_held(s, log, x),
        None => c.v_phase_spec() is Open ==> forall|m: int, f: SpecFrame| 0 <= m < log.len() && #[trigger] carries(log[m], f) ==> !(f is Stream),
    }
}

/// The glue's invariant of the RESET_STREAM frames its connection sent.
pub open spec fn resets_ok(c: SpecConn) -> bool {
    &&& resets_final(c.v_out_log())
    &&& resets_held(c, c.v_out_log())
    &&& resets_sized(c.v_out_log())
    &&& tops_held(c, c.v_out_log())
}

/// The op sent one datagram, of frames the streams allow, which moved the most sent of each stream as they say.
pub open spec fn log_said(c0: SpecConn, c1: SpecConn) -> bool {
    exists|d: SpecOutDatagram| c1.v_out_log() == #[trigger] c0.v_out_log().push(d) && dgram_written(c0, d) && dgram_moved(c0, c1, d)
}

/// `out` are the STREAM and RESET_STREAM frames of `d` (and others of its frames).
pub open spec fn frames_of(d: SpecOutDatagram, out: ISet<SpecFrame>) -> bool {
    &&& forall|f: SpecFrame| #[trigger] out.contains(f) ==> carries(d, f)
    &&& forall|f: SpecFrame| #[trigger] carries(d, f) && tx_data(f) ==> out.contains(f)
}

/// What `d` sent of the streams is what they gave it, a RESET_STREAM with the most sent as its Final Size.
#[verifier::opaque]
pub open spec fn dgram_moved(c0: SpecConn, c1: SpecConn, d: SpecOutDatagram) -> bool {
    &&& exists|out: ISet<SpecFrame>| frames_of(d, out) && #[trigger] conn_hist_sent(c0, c1, ISet::empty(), None, out)
    &&& forall|f: SpecFrame| #[trigger] carries(d, f) && tx_data(f) ==> frame_held(c1.streams.streams, f)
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

/// `most_sent` after one more datagram, whose STREAM frames of `x` moved it from `e0` to `e1`.
proof fn lemma_most_push(l: Seq<SpecOutDatagram>, d: SpecOutDatagram, out: ISet<SpecFrame>, x: u64, e0: u64, e1: u64)
    requires
        most_sent(l, x, e0),
        frames_of(d, out),
        top_moved(out, x, e0, e1),
    ensures
        most_sent(l.push(d), x, e1),
{
    reveal(most_sent);
    let l1 = l.push(d);
    assert forall|m: int, f: SpecFrame| 0 <= m < l1.len() && #[trigger] carries(l1[m], f) implies (f matches SpecFrame::Stream {
        stream_id,
        offset,
        data,
        ..
    } ==> stream_id == x ==> offset + data.len() <= e1) by {
        if m < l.len() {
            assert(carries(l[m], f));
        } else if f is Stream {
            assert(carries(d, f) && tx_data(f));
            assert(out.contains(f));
        }
    }
    if e1 != 0 {
        if e1 == e0 {
            let (m, f) = choose|m: int, f: SpecFrame| 0 <= m < l.len() && #[trigger] carries(l[m], f) && ends_at(f, x, e0);
            assert(l1[m] == l[m]);
            assert(carries(l1[m], f) && ends_at(f, x, e1));
        } else {
            let f = choose|f: SpecFrame| #[trigger] out.contains(f) && ends_at(f, x, e1);
            assert(l1[l.len() as int] == d);
            assert(carries(l1[l.len() as int], f) && ends_at(f, x, e1));
        }
    }
}

/// `most_sent` when nothing was sent.
proof fn lemma_most_none(l: Seq<SpecOutDatagram>, x: u64)
    requires
        ends_within(l, x, 0),
    ensures
        most_sent(l, x, 0),
{
    reveal(most_sent);
}

proof fn lemma_most_within(l: Seq<SpecOutDatagram>, x: u64, e: u64)
    requires
        most_sent(l, x, e),
    ensures
        ends_within(l, x, e as nat),
{
    reveal(most_sent);
}

/// `top_held` over an op that sent `d` (or nothing).
proof fn lemma_top_step(s0: Streams, s1: Streams, l0: Seq<SpecOutDatagram>, d: Option<SpecOutDatagram>, out: ISet<SpecFrame>, x: u64)
    requires
        top_held(s0, l0, x),
        s0.wrote(x).len() <= s1.wrote(x).len(),
        tops_at(s0, s1.tx_part(x), s1.wrote(x).len(), out, x),
        s1.tx_part(x) matches Some(q) ==> q.sent_end_spec() <= s1.wrote(x).len(),
        match d {
            Some(d) => frames_of(d, out),
            None => out == ISet::<SpecFrame>::empty(),
        },
    ensures
        top_held(
            s1,
            match d {
                Some(d) => l0.push(d),
                None => l0,
            },
            x,
        ),
{
    let l1 = match d {
        Some(d) => l0.push(d),
        None => l0,
    };
    match s1.tx_part(x) {
        Some(q) => {
            let e0 = match s0.tx_part(x) {
                Some(p) => p.sent_end_spec(),
                None => 0,
            };
            if s0.tx_part(x) is None {
                lemma_most_none(l0, x);
            }
            match d {
                Some(d) => lemma_most_push(l0, d, out, x, e0, q.sent_end_spec()),
                None => assert(q.sent_end_spec() == e0),
            }
            lemma_most_within(l1, x, q.sent_end_spec());
        },
        None => {
            assert forall|m: int, f: SpecFrame| 0 <= m < l1.len() && #[trigger] carries(l1[m], f) implies (f matches SpecFrame::Stream {
                stream_id,
                offset,
                data,
                ..
            } ==> stream_id == x ==> offset + data.len() <= s1.wrote(x).len()) by {
                if m < l0.len() {
                    assert(carries(l0[m], f));
                } else if f is Stream {
                    assert(carries(d->0, f) && tx_data(f));
                    assert(out.contains(f));
                }
            }
        },
    }
}

/// `tops_held` over an op that sent `d` (or nothing).
proof fn lemma_tops_step(
    c0: SpecConn,
    c1: SpecConn,
    src: ISet<SpecFrame>,
    w: Option<(u64, Seq<u8>)>,
    d: Option<SpecOutDatagram>,
    out: ISet<SpecFrame>,
    stp: Option<u64>,
)
    requires
        tops_held(c0, c0.v_out_log()),
        conn_hist_by(c0, c1, src, w, out, stp),
        conn_no_revival(c0, c1),
        match d {
            Some(d) => frames_of(d, out) && dgram_written(c0, d) && c1.v_out_log() == c0.v_out_log().push(d),
            None => out == ISet::<SpecFrame>::empty() && c1.v_out_log() == c0.v_out_log(),
        },
        c1.streams.streams matches Some(s) ==> s.wf(),
    ensures
        tops_held(c1, c1.v_out_log()),
{
    let (l0, l1) = (c0.v_out_log(), c1.v_out_log());
    reveal(tops_held);
    match (c0.streams.streams, c1.streams.streams) {
        (Some(s0), Some(s1)) => {
            reveal(hist_core);
            crate::streams::lemma_wf_tops(s1);
            assert forall|x: u64| #[trigger] top_held(s1, l1, x) by {
                assert(top_held(s0, l0, x));
                assert(s1.wrote(x) == s0.wrote(x) + crate::streams::write_on(w, x));
                assert(tops_at(s0, s1.tx_part(x), s1.wrote(x).len(), out, x));
                lemma_top_step(s0, s1, l0, d, out, x);
            }
        },
        (None, _) => {
            if c1.v_phase_spec() is Open || c1.streams.streams is Some {
                assert forall|m: int, f: SpecFrame| 0 <= m < l1.len() && #[trigger] carries(l1[m], f) implies !(f is Stream) by {
                    if m < l0.len() {
                        assert(carries(l0[m], f));
                    } else {
                        lemma_carried(c0, d->0, f);
                    }
                }
            }
            if let Some(s1) = c1.streams.streams {
                assert forall|x: u64| #[trigger] top_held(s1, l1, x) by {
                    assert(s1.rx_spec(x).ins.len() == 0);
                    lemma_most_none(l1, x);
                }
            }
        },
        _ => {},
    }
}

/// `resets_final` and `resets_held` over an op that sent `d` (or nothing).
proof fn lemma_final_step(
    c0: SpecConn,
    c1: SpecConn,
    src: ISet<SpecFrame>,
    w: Option<(u64, Seq<u8>)>,
    d: Option<SpecOutDatagram>,
    out: ISet<SpecFrame>,
    stp: Option<u64>,
)
    requires
        resets_ok(c0),
        conn_hist_by(c0, c1, src, w, out, stp),
        conn_no_revival(c0, c1),
        match d {
            Some(d) => dgram_written(c0, d) && c1.v_out_log() == c0.v_out_log().push(d),
            None => c1.v_out_log() == c0.v_out_log(),
        },
    ensures
        resets_final(c1.v_out_log()),
        resets_held(c1, c1.v_out_log()),
{
    let (l0, l1) = (c0.v_out_log(), c1.v_out_log());
    reveal(resets_held);
    reveal(hist_core);
    assert forall|m: int, f: SpecFrame| 0 <= m < l1.len() && #[trigger] carries(l1[m], f) implies abort_held(c1, f) by {
        if m < l0.len() {
            assert(carries(l0[m], f));
        } else {
            lemma_carried(c0, d->0, f);
        }
        if let SpecFrame::ResetStream { stream_id, .. } = f {
            if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
                assert(s1.reset_code(stream_id) == s0.reset_code(stream_id));
            }
        }
        if let SpecFrame::StopSending { stream_id, .. } = f {
            if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
                assert(crate::streams::stop_moved(s0.rx_spec(stream_id).stop, s1.rx_spec(stream_id).stop, stp == Some(stream_id)));
            }
        }
    }
    if d is Some {
        reveal(resets_final);
        assert forall|m: int, n: int, f: SpecFrame, g: SpecFrame|
            0 <= m <= n < l1.len() && #[trigger] carries(l1[m], f) && #[trigger] carries(l1[n], g) implies reset_then(f, g) by {
            if n < l0.len() {
                assert(carries(l0[m], f) && carries(l0[n], g));
            } else {
                lemma_carried(c0, d->0, g);
                if m < l0.len() {
                    assert(carries(l0[m], f));
                } else {
                    lemma_carried(c0, d->0, f);
                }
            }
        }
    }
}

/// An op that sent nothing keeps `resets_ok`.
pub proof fn lemma_resets_step(c0: SpecConn, c1: SpecConn, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, stp: Option<u64>)
    requires
        resets_ok(c0),
        conn_hist_by(c0, c1, src, w, ISet::empty(), stp),
        conn_no_revival(c0, c1),
        c1.v_out_log() == c0.v_out_log(),
        c1.streams.streams matches Some(s) ==> s.wf(),
    ensures
        resets_ok(c1),
{
    lemma_final_step(c0, c1, src, w, None, ISet::empty(), stp);
    lemma_tops_step(c0, c1, src, w, None, ISet::empty(), stp);
}

/// A send keeps `resets_ok`.
pub proof fn lemma_resets_log(c0: SpecConn, c1: SpecConn)
    requires
        resets_ok(c0),
        log_said(c0, c1),
        conn_no_revival(c0, c1),
        c1.streams.streams matches Some(s) ==> s.wf(),
    ensures
        resets_ok(c1),
{
    let (l0, l1) = (c0.v_out_log(), c1.v_out_log());
    let d = choose|d: SpecOutDatagram| l1 == #[trigger] l0.push(d) && dgram_written(c0, d) && dgram_moved(c0, c1, d);
    reveal(dgram_moved);
    let out = choose|out: ISet<SpecFrame>| frames_of(d, out) && #[trigger] conn_hist_sent(c0, c1, ISet::empty(), None, out);
    lemma_final_step(c0, c1, ISet::empty(), None, Some(d), out, None);
    lemma_tops_step(c0, c1, ISet::empty(), None, Some(d), out, None);
    assert(resets_sized(l1)) by {
        reveal(resets_sized);
        assert forall|m: int, f: SpecFrame| 0 <= m < l1.len() && #[trigger] carries(l1[m], f) implies (f matches SpecFrame::ResetStream {
            stream_id,
            final_size,
            ..
        } ==> most_sent(l1, stream_id, final_size)) by {
            if let SpecFrame::ResetStream { stream_id: x, final_size: e, .. } = f {
                if m < l0.len() {
                    assert(carries(l0[m], f));
                    assert(top_moved(out, x, e, e)) by {
                        assert forall|g: SpecFrame| #[trigger] out.contains(g) implies !(g matches SpecFrame::Stream { stream_id, .. }
                            && stream_id == x) by {
                            assert(carries(d, g));
                            assert(l1[l0.len() as int] == d);
                            assert(carries(l1[l0.len() as int], g));
                            reveal(resets_final);
                            assert(reset_then(f, g));
                        }
                    }
                    lemma_most_push(l0, d, out, x, e, e);
                } else {
                    assert(carries(d, f) && tx_data(f));
                    assert(frame_held(c1.streams.streams, f));
                    reveal(tops_held);
                    assert(top_held(c1.streams.streams->0, l1, x));
                }
            }
        }
    }
}

/// `lemma_resets_kept`'s `tops_held`.
proof fn lemma_kept_tops(c0: SpecConn, c1: SpecConn)
    requires
        tops_held(c0, c0.v_out_log()),
        c1.v_out_log() == c0.v_out_log(),
        c1.v_phase_spec() is Open ==> c0.v_phase_spec() is Open,
        match (c0.streams.streams, c1.streams.streams) {
            (Some(s0), Some(s1)) => s1 == s0 || hist_step(s0, s1, ISet::empty(), None),
            (None, None) => true,
            _ => false,
        },
        c1.streams.streams matches Some(s) ==> s.wf(),
    ensures
        tops_held(c1, c1.v_out_log()),
{
    reveal(tops_held);
    let l = c0.v_out_log();
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        if s1 != s0 {
            reveal(hist_core);
            crate::streams::lemma_wf_tops(s1);
            assert forall|x: u64| #[trigger] top_held(s1, l, x) by {
                assert(top_held(s0, l, x));
                assert(s1.wrote(x) == s0.wrote(x) + crate::streams::write_on(None, x));
                assert(tops_at(s0, s1.tx_part(x), s1.wrote(x).len(), ISet::empty(), x));
                lemma_top_step(s0, s1, l, None, ISet::empty(), x);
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
        c1.streams.streams matches Some(s) ==> s.wf(),
    ensures
        resets_ok(c1),
{
    lemma_kept_tops(c0, c1);
    reveal(resets_held);
    reveal(hist_core);
    let l = c0.v_out_log();
    if let (Some(s0), Some(s1)) = (c0.streams.streams, c1.streams.streams) {
        assert(codes_kept(s0, s1));
        assert forall|m: int, f: SpecFrame| 0 <= m < l.len() && #[trigger] carries(l[m], f) implies abort_held(c1, f) by {
            assert(abort_held(c0, f));
            if let SpecFrame::StopSending { stream_id, .. } = f {
                assert(s1.rx_spec(stream_id).stop == s0.rx_spec(stream_id).stop);
            }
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
        c1.streams.streams matches Some(s) ==> s.wf(),
    ensures
        resets_ok(c1),
        forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) ==> #[trigger] h3s_why(c1, gs),
{
    assert forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) implies #[trigger] h3s_why(c1, gs) by {
        reveal(hist_core);
        lemma_why_same(c0, c1, gs);
    }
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
        c1.streams.streams matches Some(s) ==> s.wf(),
    ensures
        resets_ok(c1),
        forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) ==> #[trigger] h3s_why(c1, gs),
{
    assert forall|gs: crate::h3s_why::Grounds| h3s_why(c0, gs) implies #[trigger] h3s_why(c1, gs) by {
        reveal(hist_core);
        lemma_why_same(c0, c1, gs);
    }
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_phase_spec(c1);
    lemma_unfold_v_out_log(c0);
    lemma_unfold_v_out_log(c1);
    lemma_resets_kept(c0, c1);
}

/// Every frame polled is in the datagram (`polled_placed`).
proof fn lemma_placed_in(p: Seq<SpecFrame>, d: SpecOutDatagram, i: int)
    requires
        crate::conn::polled_placed(p, d),
        0 <= i < p.len(),
    ensures
        carries(d, p[i]),
{
    let m = d.packets.len() - 1;
    let sf = d.packets[m].frames;
    let q = crate::conn::polled_streams(p);
    let n = sf.len() - q.len();
    if p[0] is HandshakeDone && i == 0 {
        let j = choose|j: int| 0 <= j < sf.len() && #[trigger] sf[j] == SpecFrame::HandshakeDone;
        assert(d.packets[m].frames[j] == p[i]);
    } else {
        let j = if p[0] is HandshakeDone { i - 1 } else { i };
        assert(q[j] == p[i]);
        assert(sf.skip(n)[j] == sf[n + j]);
        assert(d.packets[m].frames[n + j] == p[i]);
    }
}

/// Every stream frame of the datagram was polled (`polled_placed`).
proof fn lemma_placed_from(p: Seq<SpecFrame>, d: SpecOutDatagram, f: SpecFrame)
    requires
        crate::conn::polled_placed(p, d),
        carries(d, f),
        tx_data(f),
    ensures
        p.contains(f),
{
    let (m, j) = choose|m: int, j: int|
        0 <= m < d.packets.len() && 0 <= j < d.packets[m].frames.len() && #[trigger] d.packets[m].frames[j] == f;
    let sf = d.packets[m].frames;
    let q = crate::conn::polled_streams(p);
    if m == d.packets.len() - 1 {
        let n = sf.len() - q.len();
        assert(j >= n);
        assert(sf.skip(n)[j - n] == sf[j]);
        assert(q[j - n] == f);
        assert(p[if p[0] is HandshakeDone { j - n + 1 } else { j - n }] == f);
    } else {
        assert(crate::conn::plain_frames(d.packets[m].frames));
    }
}

/// A send: one datagram (`log_said`), or none.
pub proof fn lemma_resets_sent(c0: SpecConn, c1: SpecConn, now: u64, r: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(c0, c1, now, r),
    ensures
        match r {
            Some(_) => log_said(c0, c1),
            None => c1.v_out_log() == c0.v_out_log() && conn_hist_step(c0, c1, ISet::empty(), None),
        },
{
    lemma_unfold_v_streams_view(c0);
    lemma_unfold_v_streams_view(c1);
    let p = c1.v_polled();
    if let Some(d) = r {
        assert(v_transmit_ok(c0, c1, d));
        assert(dgram_written(c0, d));
        assert(c1.v_out_log() == c0.v_out_log().push(d));
        assert(dgram_moved(c0, c1, d)) by {
            reveal(dgram_moved);
            let out = frame_set(p);
            assert forall|f: SpecFrame| #[trigger] out.contains(f) implies carries(d, f) by {
                let i = choose|i: int| 0 <= i < p.len() && p[i] == f;
                lemma_placed_in(p, d, i);
            }
            assert forall|f: SpecFrame| #[trigger] carries(d, f) && tx_data(f) implies out.contains(f) && frame_held(c1.streams.streams, f) by {
                lemma_placed_from(p, d, f);
                let i = choose|i: int| 0 <= i < p.len() && p[i] == f;
                assert(frame_held(c1.v_streams_view(), p[i]));
            }
            assert(frames_of(d, out));
            assert(conn_hist_sent(c0, c1, ISet::empty(), None, out));
        }
    } else {
        assert(p =~= Seq::<SpecFrame>::empty());
        lemma_frame_set_empty();
    }
}

/// A connection that sent nothing.
pub proof fn lemma_resets_init(c: SpecConn)
    requires
        c.v_out_log().len() == 0,
        c.streams.streams is None,
    ensures
        resets_ok(c),
        forall|gs: crate::h3s_why::Grounds| #[trigger] h3s_why(c, gs),
{
    reveal(h3s_why);
    reveal(resets_final);
    reveal(resets_held);
    reveal(resets_sized);
    reveal(tops_held);
}

} // verus!
