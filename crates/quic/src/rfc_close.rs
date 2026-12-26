//! What a client's frames may and must end the connection with (RFC 9000 §4, §5.1.1, §11, §13.1, §19), read off the
//! frames received (`g`) and sent (`s`) only: no state of the server is in these fns, so the master theorem and a
//! reviewer can read them against the RFC. `*_must` is a MUST: the connection ends. `*_may` holds every code an RFC
//! allows, the MUSTs' and the SHOULDs' and MAYs' among them. `*_tied` says a server state judges as they do; its lemmas
//! give, for `frame_stop` (conn/frame_stop.rs), both directions.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{counted, credit_before, largest_received_offset, lemma_recv_anchor, limit_sent, rfc_final_size, stream_frames, SpecRecvIn};
#[cfg(verus_keep_ghost)]
use crate::stream_id::{peer_id_allowed, OPEN_UNI};
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::credits;
#[allow(unused_imports)]
use crate::sent::RecFrame;
#[cfg(verus_keep_ghost)]
use crate::streams::*;
#[allow(unused_imports)]
use crate::tp::SpecTp;

verus! {

// ---- Streams: §4.1, §4.5, §4.6, §19.4 to §19.13 ----

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# The final size is the amount of flow control credit that is consumed
//# by a stream.
/// What the client sent on stream `id`: the largest offset, and the final size once a frame says it. From then on both
/// stand (§4.5: "Once a final size for a stream is known, it cannot change").
pub open spec fn got(g: Seq<SpecFrame>, id: u64) -> (nat, Option<nat>)
    decreases g.len(),
{
    if g.len() == 0 {
        (0, None)
    } else {
        let p = got(g.drop_last(), id);
        got_next(p, g.last(), id)
    }
}

pub open spec fn got_next(p: (nat, Option<nat>), f: SpecFrame, id: u64) -> (nat, Option<nat>) {
    if !(f is Stream || f is ResetStream) || frame_stream_id(f) != Some(id) || p.1 is Some {
        p
    } else {
        let e = frame_end(f);
        (if e > p.0 { e } else { p.0 }, if frame_final(f) { Some(e) } else { None })
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.9
//# All data sent in STREAM frames counts toward this limit.  The sum of
//# the final sizes on all streams -- including streams in terminal states
//# -- MUST NOT exceed the value advertised by a receiver.
/// The credit all streams consumed: each frame adds what it moves its stream's largest offset by.
pub open spec fn used(g: Seq<SpecFrame>) -> nat
    decreases g.len(),
{
    if g.len() == 0 {
        0
    } else {
        let q = g.drop_last();
        used(q) + match frame_stream_id(g.last()) {
            Some(id) => (got(g, id).0 - got(q, id).0) as nat,
            None => 0,
        }
    }
}

/// No frame of `s` opens our stream `id` (§3.1: the first STREAM frame does, or RESET_STREAM): the client cannot know
/// that we opened it.
pub open spec fn unseen(s: Seq<SpecFrame>, id: u64) -> bool {
    forall|i: int| 0 <= i < s.len() ==> frame_opens(#[trigger] s[i]) != Some(id)
}

/// The frame names a stream it may not: one only we send on (`Stream`, `ResetStream`, `StreamDataBlocked`) or only
/// the client does (`MaxStreamData`, `StopSending`), or a bidirectional stream of ours: we open none.
pub open spec fn wrong_way(f: SpecFrame, id: u64) -> bool {
    ||| id % 4 == 1
    ||| id % 4 == 3 && (f is Stream || f is ResetStream || f is StreamDataBlocked)
    ||| id % 4 == 2 && (f is MaxStreamData || f is StopSending)
}

/// The client may not open stream `id` yet: it is past the largest limit we sent for its type (§4.6).
pub open spec fn past_limit(p: SpecTp, s: Seq<SpecFrame>, id: u64) -> bool {
    id % 2 == 0 && !peer_id_allowed(id, streams_limit(p, s, id % 4 == 0))
}

pub open spec fn streams_limit(p: SpecTp, s: Seq<SpecFrame>, bidi: bool) -> u64 {
    max_streams_after(bidi, if bidi { p.initial_max_streams_bidi } else { p.initial_max_streams_uni }, s)
}

pub open spec fn data_limit(p: SpecTp, s: Seq<SpecFrame>) -> u64 {
    max_data_after(p.initial_max_data, s)
}

pub open spec fn stream_limit(p: SpecTp, s: Seq<SpecFrame>, id: u64) -> nat {
    max_stream_data_after(id, if id % 4 == 0 {
        p.initial_max_stream_data_bidi_remote
    } else {
        p.initial_max_stream_data_uni
    } as nat, s)
}

/// Each credit frame of `s` advertises no less than those before it and the transport parameters `p` did, and is for a stream they let
/// the client open; no frame of `s` says that we are blocked.
pub open spec fn credit_rises(p: SpecTp, s: Seq<SpecFrame>) -> bool {
    grants_rise(
        p.initial_max_data,
        |j: u64| if j % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni } as nat,
        |b: bool| if b { p.initial_max_streams_bidi } else { p.initial_max_streams_uni },
        s,
    )
}

/// STREAM or RESET_STREAM frame `f` on stream `id` takes it past the largest limit we sent for the stream, or all
/// streams past the largest we sent for the connection.
pub open spec fn past_credit(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, id: u64, f: SpecFrame) -> bool {
    ||| frame_end(f) > stream_limit(p, s, id)
    ||| used(g) + got_next(got(g, id), f, id).0 - got(g, id).0 > data_limit(p, s)
}

/// `f` contradicts the final size of stream `id`: it changes it, passes it, or sets one below what was sent.
pub open spec fn final_size_broken(g: Seq<SpecFrame>, id: u64, f: SpecFrame) -> bool {
    ||| got(g, id).1 matches Some(n) && (frame_end(f) > n || frame_final(f) && frame_end(f) != n)
    ||| frame_final(f) && frame_end(f) < got(g, id).0
}

/// Received after `g` when `s` had been sent, the STREAM-layer frame `f` must end the connection, `c` a code for it.
/// §19.5 and §19.10 speak of streams of ours "not yet created", which nothing sent shows before the first frame on one;
/// past `OPEN_UNI`, the most we ever open, none is.
pub open spec fn stream_must(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, f: SpecFrame, c: u64) -> bool {
    frame_stream_id(f) matches Some(id) && {
        ||| c == STREAM_STATE_ERROR && (wrong_way(f, id) || id % 4 == 3 && id / 4 >= OPEN_UNI)
        ||| c == STREAM_LIMIT_ERROR && past_limit(p, s, id)
        ||| c == FLOW_CONTROL_ERROR && (f is Stream || f is ResetStream) && got(g, id).1 is None && past_credit(p, g, s, id, f)
    }
}

/// The same, `c` any code an RFC gives: also FINAL_SIZE_ERROR (§4.5's SHOULD), the flow control error on a stream whose
/// final size is known, and STREAM_STATE_ERROR for a stream of ours we sent nothing on.
pub open spec fn stream_may(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, f: SpecFrame, c: u64) -> bool {
    frame_stream_id(f) matches Some(id) && {
        ||| c == STREAM_STATE_ERROR && (wrong_way(f, id) || id % 4 == 3 && unseen(s, id))
        ||| c == STREAM_LIMIT_ERROR && past_limit(p, s, id)
        ||| c == FLOW_CONTROL_ERROR && id % 2 == 0 && (f is Stream || f is ResetStream) && past_credit(p, g, s, id, f)
        //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
        //# If a
        //# RESET_STREAM or STREAM frame is received indicating a change in the
        //# final size for the stream, an endpoint SHOULD respond with an error
        //# of type FINAL_SIZE_ERROR; see Section 11 for details on error
        //# handling.
        ||| c == FINAL_SIZE_ERROR && (f is Stream || f is ResetStream) && final_size_broken(g, id, f)
    }
}

/// The streams `t` judge a frame by what `g` and `s` say: what each stream received, the limits sent, and that each
/// stream of ours with a frame in `s` is created.
#[verifier::opaque]
pub open spec fn streams_tied(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams) -> bool {
    &&& t.wf()
    &&& forall|j: u64| (counted(#[trigger] t.rx_spec(j)), t.rx_spec(j).final_size) == got(g, j)
    &&& t.conn_credit() == used(g)
    &&& t.conn_recv_spec().limit_spec() == data_limit(p, s)
    &&& forall|j: u64| j % 2 == 0 ==> #[trigger] t.rx_spec(j).limit == stream_limit(p, s, j)
    &&& forall|b: bool| #[trigger] t.peer_limit(b) == streams_limit(p, s, b)
    &&& own_seen_made(s, t)
    &&& credit_rises(p, s)
    // What we may send: the client's credit is of the frames received, and every byte sent is counted against it.
    &&& t.grants_spec().fs == credits(g)
    &&& ends_counted(t, s)
    &&& credit_asked(g, s)
    &&& windows_tied(p, t)
    // §3.2: a stream the client reset waits for no more of its data.
    &&& forall|j: u64| #[trigger] rst_in(g, j) ==> all_here(t.rx_spec(j))
    // §3.5: we stop where the client asked it.
    &&& forall|j: u64| j % 4 == 0 && #[trigger] stop_asked(g, j) ==> stop_met(t, j)
}

/// A STREAM or RESET_STREAM frame of `g` is on stream `id`: the client opened it.
pub open spec fn named(g: Seq<SpecFrame>, id: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) is Stream || g[i] is ResetStream) && frame_stream_id(g[i]) == Some(id)
}

/// Each MAX_STREAM_DATA of `s` is for a stream that a frame of `g` is on.
#[verifier::opaque]
pub open spec fn credit_asked(g: Seq<SpecFrame>, s: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]) matches SpecFrame::MaxStreamData { stream_id, .. } ==> named(g, stream_id))
}

/// Bytes came on the stream: a frame brought them.
proof fn lemma_got_named(g: Seq<SpecFrame>, id: u64)
    requires
        got(g, id).0 > 0,
    ensures
        named(g, id),
    decreases g.len(),
{
    let q = g.drop_last();
    if got(q, id).0 > 0 {
        lemma_got_named(q, id);
        let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) is Stream || q[i] is ResetStream) && frame_stream_id(q[i]) == Some(id);
        assert(g[i] == q[i]);
    } else {
        assert(g[g.len() - 1] == g.last());
    }
}

/// One more frame received takes no name away.
proof fn lemma_asked_more(g: Seq<SpecFrame>, s: Seq<SpecFrame>, f: SpecFrame)
    requires
        credit_asked(g, s),
    ensures
        credit_asked(g.push(f), s),
{
    reveal(credit_asked);
    assert forall|i: int| 0 <= i < s.len() implies ((#[trigger] s[i]) matches SpecFrame::MaxStreamData { stream_id, .. } ==> named(g.push(f), stream_id)) by {
        if let SpecFrame::MaxStreamData { stream_id: id, .. } = s[i] {
            let x = choose|x: int| 0 <= x < g.len() && ((#[trigger] g[x]) is Stream || g[x] is ResetStream) && frame_stream_id(g[x]) == Some(id);
            assert(g.push(f)[x] == g[x]);
        }
    }
}

/// The frames `fs` sent after `s`, each MAX_STREAM_DATA among them for a stream of which bytes came.
proof fn lemma_asked_sent(g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams, fs: Seq<SpecFrame>)
    requires
        credit_asked(g, s),
        forall|j: u64| (counted(#[trigger] t.rx_spec(j)), t.rx_spec(j).final_size) == got(g, j),
        crate::streams::grants_read(t, fs),
    ensures
        credit_asked(g, s + fs),
{
    reveal(credit_asked);
    assert forall|i: int| 0 <= i < (s + fs).len() implies ((#[trigger] (s + fs)[i]) matches SpecFrame::MaxStreamData { stream_id, .. } ==> named(g, stream_id)) by {
        if i < s.len() {
            assert((s + fs)[i] == s[i]);
        } else {
            assert((s + fs)[i] == fs[i - s.len()]);
            if let SpecFrame::MaxStreamData { stream_id: id, .. } = fs[i - s.len()] {
                assert((counted(t.rx_spec(id)), t.rx_spec(id).final_size) == got(g, id));
                lemma_got_named(g, id);
            }
        }
    }
}

/// The windows the streams started with are those our transport parameters gave (§18.2).
pub open spec fn windows_tied(p: SpecTp, t: Streams) -> bool {
    &&& t.init_max_data() == p.initial_max_data
    &&& t.init_max_streams(true) == p.initial_max_streams_bidi
    &&& t.init_max_streams(false) == p.initial_max_streams_uni
    &&& forall|j: u64| #[trigger] t.rx_window(j) == (if j % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni })
}

/// One frame more: a RESET_STREAM of stream `j`, or one that was there.
proof fn lemma_rst_push(g: Seq<SpecFrame>, f: SpecFrame, j: u64)
    requires
        rst_in(g.push(f), j),
    ensures
        rst_in(g, j) || (f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == j),
{
    let h = g.push(f);
    let i = choose|i: int| 0 <= i < h.len() && (#[trigger] h[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == j);
    if i < g.len() {
        assert(g[i] == h[i]);
    }
}

/// ... or a STOP_SENDING.
proof fn lemma_stp_push(g: Seq<SpecFrame>, f: SpecFrame, j: u64)
    requires
        stop_asked(g.push(f), j),
    ensures
        stop_asked(g, j) || (f matches SpecFrame::StopSending { stream_id, .. } && stream_id == j),
{
    let h = g.push(f);
    let i = choose|i: int| 0 <= i < h.len() && (#[trigger] h[i] matches SpecFrame::StopSending { stream_id, .. } && stream_id == j);
    if i < g.len() {
        assert(g[i] == h[i]);
    }
}

/// What the client acknowledged, and what we reset, stays so.
proof fn lemma_met_stays(t: Streams, t2: Streams, j: u64)
    requires
        stop_met(t, j),
        got_kept(t, t2),
        ends_up(t, t2),
    ensures
        stop_met(t2, j),
{
    let (m, n) = (t.marks_spec(), t2.marks_spec());
    if reset_got(j, m) {
        let (code, final_size) = choose|code: u64, final_size: u64| m.got.contains(#[trigger] is(RecFrame::ResetStream { id: j, code, final_size }));
        assert(n.got.contains(is(RecFrame::ResetStream { id: j, code, final_size })));
    }
}

/// `stream_stop` is the RFC's: it stops only for `stream_may`'s reasons, with their code, and for each of `stream_must`'s.
pub proof fn lemma_streams_judge(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams, f: SpecFrame)
    requires
        streams_tied(p, g, s, t),
    ensures
        crate::conn::stream_stop(t, f) matches Some(c) ==> stream_may(p, g, s, f, c),
        forall|c: u64| #[trigger] stream_must(p, g, s, f, c)
            ==> crate::conn::stream_stop(t, f) is Some,
{
    reveal(streams_tied);
    if frame_stream_id(f) is Some {
        let id = frame_stream_id(f)->0;
        t.lemma_wf();
        t.ids_spec().lemma_wf();
        assert(t.ids_spec().local_uni_created_spec(id) == (id % 4 == 3 && id / 4 < t.ids_spec().local_uni_spec().used_spec()));
        assert(t.peer_limit(true) == streams_limit(p, s, true) && t.peer_limit(false) == streams_limit(p, s, false));
        assert((counted(t.rx_spec(id)), t.rx_spec(id).final_size) == got(g, id));
        t.lemma_fc_terms(id, f);
        if t.is_removed(id) {
            t.lemma_removed_final(id);
        }
    }
}

// ---- How the tie is kept ----

/// The inputs a frame gives its stream's receiving part move what it counts and its final size as `got_next` does.
proof fn lemma_ins_got(t: Seq<SpecRecvIn>, f: SpecFrame, w: u64)
    requires
        f is Stream || f is ResetStream,
        rfc_final_size(t) matches Some(n) ==> n >= largest_received_offset(stream_frames(t)) && (frame_final(f) ==> frame_end(f) == n),
        rfc_final_size(t) is None && frame_final(f) ==> frame_end(f) >= largest_received_offset(stream_frames(t)),
    ensures
        ({
            let t2 = t + frame_recv_ins(f);
            &&& (credit_before(t2), rfc_final_size(t2)) == got_next((credit_before(t), rfc_final_size(t)), f, frame_stream_id(f)->0)
            &&& limit_sent(w, t2) == limit_sent(w, t)
        }),
{
    reveal(credit_before);
    let i = frame_recv_ins(f);
    let t1 = t.push(i[0]);
    assert(t1.drop_last() =~= t);
    reveal_with_fuel(rfc_final_size, 2);
    reveal_with_fuel(stream_frames, 2);
    reveal_with_fuel(limit_sent, 2);
    if f is Stream {
        let t2 = t1.push(i[1]);
        assert(t + i =~= t2);
        assert(t2.drop_last() =~= t1);
        assert(rfc_final_size(t2) == rfc_final_size(t1) && stream_frames(t2) == stream_frames(t1) && limit_sent(w, t2) == limit_sent(w, t1));
        let e = (f->Stream_offset as nat, f->Stream_data);
        assert(stream_frames(t1) == stream_frames(t).push(e));
        assert(stream_frames(t).push(e).drop_last() =~= stream_frames(t));
    } else {
        assert(t + i =~= t1);
    }
}

/// A STOP_SENDING that reached our sending part moves nothing frames are judged by.
proof fn lemma_stop_got(t: Seq<SpecRecvIn>, w: u64)
    ensures
        ({
            let t2 = t + seq![SpecRecvIn::PeerStop];
            &&& credit_before(t2) == credit_before(t)
            &&& rfc_final_size(t2) == rfc_final_size(t)
            &&& limit_sent(w, t2) == limit_sent(w, t)
        }),
{
    reveal(credit_before);
    let t2 = t.push(SpecRecvIn::PeerStop);
    assert(t + seq![SpecRecvIn::PeerStop] =~= t2);
    assert(t2.drop_last() =~= t);
}

/// A stream we stopped stays stopped, whatever it is given.
proof fn lemma_stop_stays(j: u64, w: u64, t: Seq<SpecRecvIn>, x: Seq<SpecRecvIn>)
    ensures
        crate::streams::stop_stays(crate::recv_stream::rfc_recv(j, w, t), crate::recv_stream::rfc_recv(j, w, t + x)),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(t + x =~= t);
    } else {
        lemma_stop_stays(j, w, t, x.drop_last());
        assert(t + x =~= (t + x.drop_last()).push(x.last()));
        reveal(crate::recv_stream::rfc_recv_step);
        reveal(crate::recv_stream::recv_deliver);
        crate::recv_stream::lemma_recv_push(j, w, t + x.drop_last(), x.last());
    }
}

/// Stream `j` of `t2`, after the frame `f` that broke no rule.
#[verifier::spinoff_prover]
proof fn lemma_moved_stream(t: Streams, f: SpecFrame, t2: Streams, j: u64)
    requires
        t.wf(),
        t2.wf(),
        crate::conn::stream_stop(t, f) is None,
        crate::conn::streams_move(t, f, t2),
    ensures
        (counted(t2.rx_spec(j)), t2.rx_spec(j).final_size) == got_next((counted(t.rx_spec(j)), t.rx_spec(j).final_size), f, j),
        t2.rx_spec(j).limit == t.rx_spec(j).limit,
        counted(t.rx_spec(j)) == credit_before(t.rx_trace(j)),
        counted(t2.rx_spec(j)) == credit_before(t2.rx_trace(j)),
        crate::streams::stop_stays(t.rx_spec(j), t2.rx_spec(j)),
        f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == j ==> all_here(t2.rx_spec(j)),
{
    let w = t.rx_window(j);
    let (a, b) = (t.rx_trace(j), t2.rx_trace(j));
    t.lemma_rx_history();
    t2.lemma_rx_history();
    assert(t.rx_spec(j).err is None && t2.rx_spec(j).err is None);
    assert(t2.rx_window(j) == w);
    lemma_recv_anchor(j, w, a);
    lemma_recv_anchor(j, w, b);
    assert(b == rx_trace_after(t, f, Ok(()), j) + stop_ins(t, t2, f, j));
    assert(crate::streams::stop_stays(t.rx_spec(j), t2.rx_spec(j))) by {
        lemma_stop_stays(j, w, a, rx_trace_after(t, f, Ok(()), j).skip(a.len() as int) + stop_ins(t, t2, f, j));
        assert(b =~= a + (rx_trace_after(t, f, Ok(()), j).skip(a.len() as int) + stop_ins(t, t2, f, j)));
    }
    if frame_stream_id(f) == Some(j) && (f is Stream || f is ResetStream) {
        assert(b =~= rx_trace_after(t, f, Ok(()), j));
        if t.is_removed(j) {
            t.lemma_removed_final(j);
        } else {
            t.lemma_fc_terms(j, f);
            reveal(credit_before);
            lemma_ins_got(a, f, w);
            if f is ResetStream {
                let x = frame_recv_ins(f);
                assert(x =~= seq![x[0]]);
                assert(b =~= a.push(x[0]));
                reveal(crate::recv_stream::rfc_recv_step);
                crate::recv_stream::lemma_recv_push(j, w, a, x[0]);
            }
        }
    } else if stop_ins(t, t2, f, j).len() > 0 {
        assert(b =~= a + seq![SpecRecvIn::PeerStop]);
        lemma_stop_got(a, w);
    } else {
        assert(b =~= a);
    }
}

/// Streams that lost a credit frame of `g`, or noted one that did not come, are refused.
pub proof fn lemma_credit_lost_rejects(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams)
    requires
        t.grants_spec().fs != credits(g),
    ensures
        !streams_tied(p, g, s, t),
{
    reveal(streams_tied);
}

/// Streams just made for the transport parameters `p`: nothing received, nothing sent.
pub proof fn lemma_tied_new(p: SpecTp, t: Streams)
    requires
        t.wf(),
        forall|j: u64| #[trigger] t.rx_trace(j) == Seq::<SpecRecvIn>::empty(),
        forall|j: u64| #[trigger] t.rx_window(j) == (if j % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni }),
        t.conn_recv_spec().limit_spec() == p.initial_max_data,
        t.peer_limit(true) == p.initial_max_streams_bidi,
        t.peer_limit(false) == p.initial_max_streams_uni,
        windows_tied(p, t),
        t.grants_spec().fs.len() == 0,
    ensures
        streams_tied(p, Seq::empty(), Seq::empty(), t),
{
    reveal(streams_tied);
    reveal(credit_asked);
    assert(t.grants_spec().fs =~= credits(Seq::empty()));
    lemma_credit_none(t);
}

/// The tie holds of the next frame's judge once `f`, which broke no rule, is received.
pub proof fn lemma_tied_frame(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams, f: SpecFrame, t2: Streams)
    requires
        streams_tied(p, g, s, t),
        crate::conn::stream_stop(t, f) is None,
        crate::conn::streams_move(t, f, t2),
    ensures
        streams_tied(p, g.push(f), s, t2),
{
    reveal(streams_tied);
    lemma_asked_more(g, s, f);
    let g2 = g.push(f);
    assert(g2.drop_last() =~= g);
    assert forall|j: u64| (counted(#[trigger] t2.rx_spec(j)), t2.rx_spec(j).final_size) == got(g2, j) by {
        lemma_moved_stream(t, f, t2, j);
        assert((counted(t.rx_spec(j)), t.rx_spec(j).final_size) == got(g, j));
    }
    assert forall|j: u64| j % 2 == 0 implies #[trigger] t2.rx_spec(j).limit == stream_limit(p, s, j) by {
        lemma_moved_stream(t, f, t2, j);
        assert(t.rx_spec(j).limit == stream_limit(p, s, j));
    }
    let x = match frame_stream_id(f) {
        Some(id) => id,
        None => 0,
    };
    assert forall|j: u64| j != x implies credit_before(#[trigger] t2.rx_trace(j)) == credit_before(t.rx_trace(j)) by {
        lemma_moved_stream(t, f, t2, j);
    }
    lemma_credit_moved(t, t2, x);
    lemma_moved_stream(t, f, t2, x);
    assert((counted(t.rx_spec(x)), t.rx_spec(x).final_size) == got(g, x));
    t.lemma_wf();
    t2.lemma_wf();
    t.ids_spec().lemma_wf();
    t2.ids_spec().lemma_wf();
    assert(own_seen_made(s, t2));
    lemma_ends_kept(t, t2, s);
    assert forall|j: u64| #[trigger] rst_in(g2, j) implies all_here(t2.rx_spec(j)) by {
        lemma_rst_push(g, f, j);
        lemma_moved_stream(t, f, t2, j);
    }
    assert forall|j: u64| j % 4 == 0 && #[trigger] stop_asked(g2, j) implies stop_met(t2, j) by {
        lemma_stp_push(g, f, j);
        if stop_asked(g, j) {
            lemma_met_stays(t, t2, j);
        } else if !t2.send_reset(j) {
            lemma_coded(t2, j);
            lemma_stop_met(t, j);
            lemma_met_stays(t, t2, j);
        }
    }
}

/// A frame of another layer changes nothing.
pub proof fn lemma_tied_other(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams, f: SpecFrame)
    requires
        streams_tied(p, g, s, t),
        !is_stream_layer_frame(f),
    ensures
        streams_tied(p, g.push(f), s, t),
{
    reveal(streams_tied);
    lemma_asked_more(g, s, f);
    let g2 = g.push(f);
    assert(g2.drop_last() =~= g);
    assert(forall|j: u64| got(g2, j) == got(g, j));
    assert forall|j: u64| #[trigger] rst_in(g2, j) implies all_here(t.rx_spec(j)) by {
        lemma_rst_push(g, f, j);
    }
    assert forall|j: u64| j % 4 == 0 && #[trigger] stop_asked(g2, j) implies stop_met(t, j) by {
        lemma_stp_push(g, f, j);
    }
}

/// A step that neither receives nor sends a frame keeps the tie: it moves no limit and nothing received.
pub proof fn lemma_tied_kept(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams, t2: Streams)
    requires
        streams_tied(p, g, s, t),
        t2.wf(),
        judges_kept(t, t2),
    ensures
        streams_tied(p, g, s, t2),
{
    reveal(streams_tied);
    assert forall|j: u64| rx_size_same(t.rx_spec(j), #[trigger] t2.rx_spec(j)) by {
        assert(rx_judges_same(t.rx_spec(j), t2.rx_spec(j)));
    }
    lemma_same_credit(t, t2);
    lemma_ends_kept(t, t2, s);
    assert forall|j: u64| j % 4 == 0 && #[trigger] stop_asked(g, j) implies stop_met(t2, j) by {
        lemma_met_stays(t, t2, j);
    }
    assert forall|j: u64| #[trigger] rst_in(g, j) implies all_here(t2.rx_spec(j)) by {
        assert(rx_judges_same(t.rx_spec(j), t2.rx_spec(j)));
    }
    assert forall|j: u64| (counted(#[trigger] t2.rx_spec(j)), t2.rx_spec(j).final_size) == got(g, j) by {
        assert(rx_judges_same(t.rx_spec(j), t2.rx_spec(j)));
    }
    assert forall|j: u64| j % 2 == 0 implies #[trigger] t2.rx_spec(j).limit == stream_limit(p, s, j) by {
        assert(rx_judges_same(t.rx_spec(j), t2.rx_spec(j)));
    }
    t.lemma_wf();
    t2.lemma_wf();
    t.ids_spec().lemma_wf();
    t2.ids_spec().lemma_wf();
}

/// Largest offsets and final sizes the same: the connection's credit is.
proof fn lemma_same_credit(t: Streams, t2: Streams)
    requires
        t.wf(),
        t2.wf(),
        forall|j: u64| rx_size_same(t.rx_spec(j), #[trigger] t2.rx_spec(j)),
    ensures
        t2.conn_credit() == t.conn_credit(),
{
    t.lemma_rx_history();
    t2.lemma_rx_history();
    assert forall|j: u64| credit_before(#[trigger] t2.rx_trace(j)) == credit_before(t.rx_trace(j)) by {
        assert(t.rx_spec(j).err is None && t2.rx_spec(j).err is None);
        assert(rx_size_same(t.rx_spec(j), t2.rx_spec(j)));
        lemma_recv_anchor(j, t.rx_window(j), t.rx_trace(j));
        lemma_recv_anchor(j, t2.rx_window(j), t2.rx_trace(j));
    }
    lemma_credit_moved(t, t2, 0);
    assert(credit_before(t2.rx_trace(0)) == credit_before(t.rx_trace(0)));
}

/// The limits after `s`, then `fs`.
proof fn lemma_after_cat(m: u64, j: u64, n: nat, b: bool, s: Seq<SpecFrame>, fs: Seq<SpecFrame>)
    ensures
        max_data_after(m, s + fs) == max_data_after(max_data_after(m, s), fs),
        max_stream_data_after(j, n, s + fs) == max_stream_data_after(j, max_stream_data_after(j, n, s), fs),
        max_streams_after(b, m, s + fs) == max_streams_after(b, max_streams_after(b, m, s), fs),
    decreases fs.len(),
{
    if fs.len() == 0 {
        assert(s + fs =~= s);
    } else {
        lemma_after_cat(m, j, n, b, s, fs.drop_last());
        assert((s + fs).drop_last() =~= s + fs.drop_last());
        assert((s + fs).last() == fs.last());
    }
}

/// A frame of another layer sent moves no limit and opens no stream.
pub proof fn lemma_tied_plain(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams, fs: Seq<SpecFrame>)
    requires
        streams_tied(p, g, s, t),
        forall|i: int| 0 <= i < fs.len() ==> !is_stream_layer_frame(#[trigger] fs[i]),
    ensures
        streams_tied(p, g, s + fs, t),
    decreases fs.len(),
{
    if fs.len() == 0 {
        assert(s + fs =~= s);
    } else {
        let a = fs.drop_last();
        lemma_tied_plain(p, g, s, t, a);
        reveal(end_counted);
        reveal(streams_tied);
        reveal(credit_asked);
        assert(forall|i: int| 0 <= i < (s + a).len() ==> (s + fs)[i] == #[trigger] (s + a)[i]);
        assert((s + fs).drop_last() =~= s + a);
        assert((s + fs).last() == fs.last());
        assert(!is_stream_layer_frame(fs[fs.len() - 1]));
        assert(ends_counted(t, s + fs)) by {
            assert forall|i: int| 0 <= i < (s + fs).len() implies end_counted(t, #[trigger] (s + fs)[i]) by {
                if i < (s + a).len() {
                    assert((s + fs)[i] == (s + a)[i]);
                }
            }
        }
        assert(credit_rises(p, s + fs)) by {
            let w = |j: u64| if j % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni } as nat;
            let m = |b: bool| if b { p.initial_max_streams_bidi } else { p.initial_max_streams_uni };
            lemma_rise_cat(p.initial_max_data, w, m, s, fs);
            lemma_rise_plain(max_data_after(p.initial_max_data, s), |j: u64| max_stream_data_after(j, w(j), s), |b: bool| max_streams_after(b, m(b), s), fs);
        }
        assert(own_seen_made(s + fs, t)) by {
            assert forall|i: int| 0 <= i < (s + fs).len() implies match frame_opens(#[trigger] (s + fs)[i]) {
                Some(j) => j % 4 == 3 ==> j / 4 < t.ids_spec().local_uni_spec().used_spec(),
                None => true,
            } by {
                if i < (s + a).len() {
                    assert((s + fs)[i] == (s + a)[i]);
                }
            }
        }
    }
}

/// The frames `fs` were sent and the limits enforced moved to what they advertise.
pub proof fn lemma_tied_sent(p: SpecTp, g: Seq<SpecFrame>, s: Seq<SpecFrame>, t: Streams, t2: Streams, fs: Seq<SpecFrame>)
    requires
        streams_tied(p, g, s, t),
        t2.wf(),
        credits_sent(t, t2, fs),
        own_seen_made(fs, t2),
        ends_counted(t2, fs),
    ensures
        streams_tied(p, g, s + fs, t2),
{
    reveal(streams_tied);
    reveal(credits_sent);
    lemma_asked_sent(g, s, t, fs);
    lemma_same_credit(t, t2);
    let s2 = s + fs;
    lemma_ends_kept(t, t2, s);
    assert forall|j: u64| j % 4 == 0 && #[trigger] stop_asked(g, j) implies stop_met(t2, j) by {
        lemma_met_stays(t, t2, j);
    }
    assert forall|j: u64| #[trigger] rst_in(g, j) implies all_here(t2.rx_spec(j)) by {
        assert(rx_size_same(t.rx_spec(j), t2.rx_spec(j)));
    }
    assert forall|i: int| 0 <= i < s2.len() implies end_counted(t2, #[trigger] s2[i]) by {
        if i < s.len() {
            assert(s2[i] == s[i]);
        } else {
            assert(s2[i] == fs[i - s.len()]);
        }
    }
    lemma_after_cat(p.initial_max_data, 0, 0, true, s, fs);
    assert forall|j: u64| (counted(#[trigger] t2.rx_spec(j)), t2.rx_spec(j).final_size) == got(g, j) by {
        assert(rx_size_same(t.rx_spec(j), t2.rx_spec(j)));
        assert((counted(t.rx_spec(j)), t.rx_spec(j).final_size) == got(g, j));
    }
    assert forall|j: u64| j % 2 == 0 implies #[trigger] t2.rx_spec(j).limit == stream_limit(p, s2, j) by {
        assert(t.rx_spec(j).limit == stream_limit(p, s, j));
        lemma_after_cat(0, j, if j % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni } as nat, true, s, fs);
    }
    assert forall|b: bool| #[trigger] t2.peer_limit(b) == streams_limit(p, s2, b) by {
        assert(t.peer_limit(b) == streams_limit(p, s, b));
        lemma_after_cat(if b { p.initial_max_streams_bidi } else { p.initial_max_streams_uni }, 0, 0, b, s, fs);
    }
    assert(credit_rises(p, s2)) by {
        let w = |j: u64| if j % 4 == 0 { p.initial_max_stream_data_bidi_remote } else { p.initial_max_stream_data_uni } as nat;
        let m = |b: bool| if b { p.initial_max_streams_bidi } else { p.initial_max_streams_uni };
        let (w1, m1) = (|j: u64| t.rx_spec(j).limit, |b: bool| t.peer_limit(b));
        let (w2, m2) = (|j: u64| max_stream_data_after(j, w(j), s), |b: bool| max_streams_after(b, m(b), s));
        lemma_rise_cat(p.initial_max_data, w, m, s, fs);
        assert forall|j: u64| j % 2 == 0 implies #[trigger] w1(j) == w2(j) by {
            assert(t.rx_spec(j).limit == stream_limit(p, s, j));
        }
        assert forall|b: bool| #[trigger] m1(b) == m2(b) by {
            assert(t.peer_limit(b) == streams_limit(p, s, b));
        }
        lemma_rise_same(data_limit(p, s), w1, m1, w2, m2, fs);
    }
    t.lemma_wf();
    t2.lemma_wf();
    t.ids_spec().lemma_wf();
    t2.ids_spec().lemma_wf();
    assert forall|i: int| 0 <= i < s2.len() implies match frame_opens(#[trigger] s2[i]) {
        Some(j) => j % 4 == 3 ==> j / 4 < t2.ids_spec().local_uni_spec().used_spec(),
        None => true,
    } by {
        if i < s.len() {
            assert(s2[i] == s[i]);
        } else {
            assert(s2[i] == fs[i - s.len()]);
        }
    }
}

} // verus!
