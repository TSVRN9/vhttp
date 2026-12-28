//! RFC 9000 §4.6 at rest: a request stream that is over in both directions has left, so its credit went back (`lemma_req_gone`): the glue
//! released it (`h3s_left_ok`, of the view between calls), and the transport keeps none that is released and at its end (`streams::tidy`).
//! And what the client may open: the streams' limit was told, and is no nearer than half a window to those it opened that have not left
//! (`lemma_streams_left`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::conn::conn_inv;
use crate::api_spec::conn_held::held;
use crate::api_spec::conn_marks::{conn_got, conn_out, st_got, st_out, st_took};
use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::conn_vocab::unfold::*;
use crate::api_spec::grants::*;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::api_spec::ld_caught::lemma_caught_all;
use crate::api_spec::ld_held::{acked_once, acks_rec, bears, Claim};
use crate::frame::SpecFrame;
use crate::h3s_ans::ans_ok;
use crate::h3s_ans::ans_one;
use crate::h3s_credit::*;
use crate::h3s_g1::*;
use crate::h3s_new::*;
use crate::h3s_pend::*;
use crate::h3s_queue::pq_has;
use crate::h3s_relall::{h3s_own_all, h3s_owed};
use crate::h3s_rest::lemma_part_rests;
use crate::h3s_rxall::*;
use crate::h3s_sent::*;
use crate::h3s_tx::{h3s_tx_all, over_said, tx_entry, tx_match, tx_one};
use crate::h3_server_api::{entry_goes, h3s_bytes_ok, h3s_bytes_on, h3s_flush_due};
use crate::rec_frames::desc_spec;
use crate::recv_stream::*;
use crate::rfc_close::*;
use crate::sent::RecFrame;
use crate::streams::*;

verus! {

/// HTTP/3 read request stream `x` to its end, and has nothing more to write there: it let go of it.
pub open spec fn let_go_of(v: SpecH3Server, s: Streams, x: u64) -> bool {
    x % 4 == 0 && s.rx_ended(x) && rx_left(v.conn, Seq::empty(), x) == 0 && !pq_has(v.pending, x) && !v.h3.v_req_answerable(x) && !v.parts.contains(x)
        ==> s.is_released(x)
}

/// What the shell reads, of every request stream between calls.
#[verifier::opaque]
pub open spec fn h3s_left_ok(v: SpecH3Server) -> bool {
    !v.h3.v_closed() ==> (v.conn.streams.streams matches Some(s) ==> forall|x: u64| #[trigger] let_go_of(v, s, x))
}

pub proof fn lemma_left_view(v: SpecH3Server, es: Option<Streams>)
    requires
        h3s_tx_all(v.conn, v.h3, es, v.pending, v.em(), Seq::empty(), None),
        h3s_own_all(v.conn, v.h3, es, v.pending, Seq::empty(), None),
        h3s_rx_ok(v),
        ans_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard),
        h3::api::h3_inv(v.h3),
        h3s_link(v.conn, es),
    ensures
        h3s_left_ok(v),
{
    reveal(h3s_left_ok);
    if let Some(s) = v.conn.streams.streams {
        if !v.h3.v_closed() {
            assert forall|x: u64| #[trigger] let_go_of(v, s, x) by {
                let e = Seq::<SpecStreamEvent>::empty();
                if x % 4 == 0 && s.rx_ended(x) && rx_left(v.conn, e, x) == 0 && !pq_has(v.pending, x) && !v.h3.v_req_answerable(x)
                    && !v.parts.contains(x) {
                    lemma_untracked(v, es, s, x);
                    reveal(h3s_own_all);
                    assert(rx_of(e, x).len() == 0);
                    assert(h3s_owed(v.conn, v.h3, es, v.pending, e, x));
                }
            }
        }
    }
}

/// HTTP/3 forgot it.
proof fn lemma_untracked(v: SpecH3Server, es: Option<Streams>, s: Streams, x: u64)
    requires
        h3s_tx_all(v.conn, v.h3, es, v.pending, v.em(), Seq::empty(), None),
        h3s_rx_ok(v),
        ans_ok(v.conn, v.h3, es, Seq::empty(), v.emitted, v.heard),
        h3::api::h3_inv(v.h3),
        !v.h3.v_closed(),
        v.conn.streams.streams == Some(s),
        x % 4 == 0,
        s.rx_ended(x),
        rx_left(v.conn, Seq::empty(), x) == 0,
        !v.h3.v_req_answerable(x),
        !v.parts.contains(x),
    ensures
        !h3s_tracks(v.h3, x),
{
    assert(!v.h3.v_uni_known(x));
    if v.h3.v_req_known(x) {
        let r = s.rx_spec(x);
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
        assert(r.events.take(r.events.len() as int) =~= r.events);
        reveal(h3s_rx_ok);
        assert(s == v.conn.streams.streams->0);
        assert(h3s_read_on(v, v.conn.streams.streams->0, x));
        assert(rx_over(r.events));
        assert(ans_one(v.conn, v.h3, es, Seq::empty(), (v.emitted)(x), (v.heard)(x), x)) by {
            reveal(ans_ok);
        }
        assert(over_said(v.h3, v.em(), x)) by {
            reveal(h3s_tx_all);
            assert(tx_one(v.conn, v.h3, es, v.pending, v.em(), Seq::empty(), None, x));
        }
    }
}

/// None of whose events was read.
pub proof fn lemma_left_unread(v: SpecH3Server)
    requires
        v.conn.streams.streams matches Some(s) ==> forall|x: u64| (#[trigger] s.rx_spec(x)).events.len() == rx_left(v.conn, Seq::empty(), x),
    ensures
        h3s_left_ok(v),
{
    reveal(h3s_left_ok);
    if let Some(s) = v.conn.streams.streams {
        assert forall|x: u64| #[trigger] let_go_of(v, s, x) by {
            lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
            assert(s.rx_spec(x).events.len() == rx_left(v.conn, Seq::empty(), x));
        }
    }
}

/// A RESET_STREAM for stream `id` was sent, and is neither in flight nor acknowledged: the client had acknowledged the stream before.
pub open spec fn cut_past(c: SpecConn, id: u64) -> bool {
    rst_in(logs(c).2, id) && !cut_told(c, id)
}

/// The client was told of our reset of stream `id`, in a packet in flight or in one acknowledged.
pub proof fn lemma_cut_stays(c: SpecConn, id: u64) -> (g: RecFrame)
    requires
        clear(c),
        c.ld.now_state().v.space_gen[2] == 0,
        cut_told(c, id),
    ensures
        stays(c.ld, g),
        g matches RecFrame::ResetStream { id: d, .. } && d == id,
{
    let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] says_told(c, RecFrame::ResetStream { id, code, final_size });
    let g = RecFrame::ResetStream { id, code, final_size };
    let q = Claim::Is(g);
    assert(conn_out(c)(q) || conn_got(c)(q));
    assert(crate::api_spec::ld_set::set_held(c.ld, conn_out(c), conn_got(c)));
    reveal(crate::api_spec::ld_set::set_held);
    g
}

/// The client acknowledged our reset of stream `id`, or had acknowledged the stream before it; or, of one we did not reset, its end and each
/// byte sent.
pub open spec fn sent_over(c: SpecConn, id: u64) -> bool {
    ||| exists|code: u64, final_size: u64| #[trigger] got_once(c, RecFrame::ResetStream { id, code, final_size })
    ||| cut_past(c, id)
    ||| {
        &&& !rst_in(logs(c).2, id)
        &&& exists|g: RecFrame| #[trigger] got_once(c, g) && has_end(g, id)
        &&& forall|o: nat| o < high_in(c, id) ==> #[trigger] byte_heard(c, id, o)
    }
}

/// Then our sending part is at its end.
proof fn lemma_sent_over(c: SpecConn, t: Streams, id: u64)
    requires
        told_all(c, t),
        logged(c),
        sent_over(c, id),
        t.tx_part(id) is Some,
    ensures
        t.tx_part(id)->0.state() is DataRecvd || t.tx_part(id)->0.state() is ResetRecvd,
{
    lemma_tied(c);
    let r = c.ld;
    if exists|code: u64, final_size: u64| #[trigger] got_once(c, RecFrame::ResetStream { id, code, final_size }) {
        let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] got_once(c, RecFrame::ResetStream { id, code, final_size });
        let q = Claim::Is(RecFrame::ResetStream { id, code, final_size });
        lemma_caught_all(r, Some(t), q);
        lemma_cut_over(t, id, code, final_size);
    } else if cut_past(c, id) {
        crate::h3s_queued::lemma_logged_cut(c, t, id);
        if reset_said(id, t.marks_spec()) {
            lemma_cut(c, t, id);
        }
        lemma_uncut(t, id);
    } else {
        lemma_not_cut(c, t, id);
        let g = choose|g: RecFrame| #[trigger] got_once(c, g) && has_end(g, id);
        let e = Claim::End { id };
        assert(acked_once(r, r.steps.len() as int, e)) by {
            reveal(acked_once);
            let (n, x) = choose|n: int, x: int| 0 <= n < r.steps.len() && #[trigger] acks_rec(r, n, x) && bears(r.at(n).fl[2][x].frames, Claim::Is(g));
            let fs = r.at(n).fl[2][x].frames;
            let i = choose|i: int| 0 <= i < fs.len() && fs[i] == g;
            assert(bears(fs, e));
        }
        lemma_caught_all(r, Some(t), e);
        lemma_part_says(t, id);
        lemma_ends_logged(c, t, id);
        assert forall|o: nat| o < t.ends_spec()[id] implies t.marks_spec().heard.contains(#[trigger] byte(id, o)) by {
            assert(byte_heard(c, id, o));
            lemma_caught_all(r, Some(t), byte(id, o));
        }
        lemma_heard_over(t, id);
    }
}

/// A reset said is in the log.
proof fn lemma_said_logged(c: SpecConn, t: Streams, id: u64)
    requires
        clear(c),
        logged(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
        reset_said(id, t.marks_spec()),
    ensures
        rst_in(logs(c).2, id),
{
    let (code, final_size) = choose|code: u64, final_size: u64| t.marks_spec().has(#[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
    let g = RecFrame::ResetStream { id, code, final_size };
    lemma_has_stays(c, t, g);
    reveal(logged);
    assert(in_log(c, g));
    let s = logs(c).2;
    let i = choose|i: int| 0 <= i < s.len() && desc_spec(#[trigger] s[i]) == Some(g);
    assert(s[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
}

proof fn lemma_not_cut(c: SpecConn, t: Streams, id: u64)
    requires
        clear(c),
        logged(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
        t.tx_part(id) is Some,
        !rst_in(logs(c).2, id),
    ensures
        !t.send_reset(id),
{
    lemma_tied(c);
    if t.send_reset(id) {
        if reset_said(id, t.marks_spec()) {
            lemma_said_logged(c, t, id);
        } else {
            lemma_uncut(t, id);
        }
    }
}

/// A frame acknowledged has each of its bytes acknowledged.
pub proof fn lemma_got_bytes(c: SpecConn, g: RecFrame, id: u64)
    requires
        got_once(c, g),
    ensures
        forall|o: nat| #[trigger] has_byte(g, id, o) ==> byte_heard(c, id, o),
{
    reveal(acked_once);
    let r = c.ld;
    let (n, x) = choose|n: int, x: int| 0 <= n < r.steps.len() && #[trigger] acks_rec(r, n, x) && bears(r.at(n).fl[2][x].frames, Claim::Is(g));
    let fs = r.at(n).fl[2][x].frames;
    let i = choose|i: int| 0 <= i < fs.len() && fs[i] == g;
    assert forall|o: nat| #[trigger] has_byte(g, id, o) implies byte_heard(c, id, o) by {
        assert(bears(fs, byte(id, o)));
    }
}

/// Nothing of an answer on stream `x` waits in the glue: no output does, or the frames sent end where the answer does.
pub open spec fn out_done(v: SpecH3Server, x: u64) -> bool {
    ||| v.pending.len() == 0
    ||| {
        &&& !rst_in(logs(v.conn).2, x)
        &&& h3s_bytes_ok(v) && !h3s_flush_due(v) && v.v_emitted(x).len() <= wire::varint::VARINT_MAX
        &&& exists|i: int| 0 <= i < logs(v.conn).2.len() && stream_of(#[trigger] logs(v.conn).2[i]) == Some(x) && end_on(logs(v.conn).2[i], x)
            == v.v_emitted(x).len()
    }
}

proof fn lemma_unqueued(v: SpecH3Server, t: Streams, x: u64)
    requires
        clear(v.conn),
        logged(v.conn),
        v.conn.ld.now_state().v.space_gen[2] == 0,
        v.conn.streams.streams == Some(t),
        t.tx_part(x) is Some,
        out_done(v, x),
    ensures
        !pq_has(v.pending, x),
{
    let c = v.conn;
    if pq_has(v.pending, x) {
        lemma_not_cut(c, t, x);
        lemma_tied(c);
        let i = choose|i: int| 0 <= i < logs(c).2.len() && stream_of(#[trigger] logs(c).2[i]) == Some(x) && end_on(logs(c).2[i], x) == v.v_emitted(x).len();
        assert(end_counted(t, logs(c).2[i])) by {
            reveal(streams_tied);
            assert(ends_counted(t, logs(c).2));
        }
        reveal(end_counted);
        lemma_ends_wrote(t, x);
        reveal(h3s_bytes_ok);
        assert(h3s_bytes_on(v, x));
        let m = v.v_emitted(x);
        assert(tx_match(t, v.pending, m, x));
        let k = choose|k: int| 0 <= k < v.pending.len() && (#[trigger] v.pending[k]).id == x;
        let e = v.pending[k];
        assert(tx_entry(t, m, e));
        assert(e.data.skip(e.off as int).len() == 0);
        assert(entry_goes(c, e));
        reveal(h3s_flush_due);
    }
}

/// The client is done with request stream `x`: it reset it, or its end is read.
pub open spec fn read_over(v: SpecH3Server, x: u64) -> bool {
    rst_in(logs(v.conn).1, x) || h3s_read(v, x).1
}

/// A request stream over in both directions has left.
pub proof fn lemma_req_gone(v: SpecH3Server, t: Streams, x: u64)
    requires
        told_all(v.conn, t),
        logged(v.conn),
        h3s_left_ok(v),
        !v.h3.v_closed(),
        v.conn.streams.events.len() == 0,
        !v.conn.v_stream_backlog(),
        x % 4 == 0,
        read_over(v, x),
        out_done(v, x),
        !v.h3.v_req_answerable(x),
        !v.parts.contains(x),
        sent_over(v.conn, x),
    ensures
        t.is_removed(x),
{
    let c = v.conn;
    lemma_tied(c);
    lemma_unfold_v_stream_backlog(c);
    lemma_part_rests(c, x);
    let r = t.rx_spec(x);
    let e = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c.streams.events) =~= e);
    assert(rx_of(e, x) =~= e);
    lemma_read_over(v, t, x);
    assert(recv_queued(r) =~= e);
    assert(!r.stop_ev) by {
        assert(ev_match(t, event_views(c.streams.events)));
        reveal(ev_match);
        assert(stop_count(e, x) == 0);
    }
    if t.tx_part(x) is None {
        lemma_no_part(t, x);
    } else {
        lemma_unqueued(v, t, x);
        assert(let_go_of(v, t, x)) by {
            reveal(h3s_left_ok);
        }
        lemma_sent_over(c, t, x);
        lemma_over_gone(t, x);
    }
}

proof fn lemma_read_over(v: SpecH3Server, t: Streams, x: u64)
    requires
        clear(v.conn),
        v.conn.streams.streams == Some(t),
        v.conn.streams.events.len() == 0,
        !v.conn.v_stream_backlog(),
        read_over(v, x),
    ensures
        terminal(t.rx_spec(x).state),
{
    let c = v.conn;
    lemma_tied(c);
    lemma_unfold_v_stream_backlog(c);
    lemma_part_rests(c, x);
    let r = t.rx_spec(x);
    let e = Seq::<SpecStreamEvent>::empty();
    assert(event_views(c.streams.events) =~= e);
    assert(rx_of(e, x) =~= e);
    if rst_in(logs(c).1, x) {
        assert(all_here(r)) by {
            reveal(streams_tied);
        }
    } else {
        assert(rx_fed(c, t, e, x) =~= r.events);
    }
}

proof fn lemma_chunk_there(fs: Seq<SpecFrame>, i: int, x: u64)
    requires
        0 <= i < fs.len(),
        fs[i] matches SpecFrame::Stream { stream_id, .. } && stream_id == x,
    ensures
        chunks_in(fs, x).len() > 0,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_chunk_there(fs.drop_last(), i, x);
    }
}

/// The client opened a stream it sent data or a reset on.
pub proof fn lemma_req_opened(c0: SpecConn, c: SpecConn, t: Streams, i: int, x: u64)
    requires
        clear(c),
        c0.streams.streams is None,
        conn_rx_run(c0, c, logs(c).1),
        c.streams.streams == Some(t),
        c.streams.events.len() == 0,
        !c.v_stream_backlog(),
        0 <= i < logs(c).1.len(),
        stream_of(logs(c).1[i]) == Some(x),
        x % 4 == 0,
    ensures
        x / 4 < t.ids_spec().peer_opened_spec(true),
{
    let g = logs(c).1;
    lemma_tied(c);
    lemma_unfold_v_stream_backlog(c);
    lemma_part_rests(c, x);
    t.lemma_rx_history();
    t.ids_spec().lemma_created_is(x);
    let r = t.rx_spec(x);
    if t.rx_trace(x).len() == 0 {
        assert(t.rx_trace(x) =~= Seq::<SpecRecvIn>::empty());
        assert(r == recv_init(t.rx_window(x))) by {
            reveal_with_fuel(rfc_recv, 1);
        }
        if g[i] is Stream {
            lemma_chunk_there(g, i, x);
            assert(rx_run_one(c0, c, g, x)) by {
                reveal(conn_rx_run);
            }
            lemma_fresh_part(x);
            assert(conn_rx(c0, x).ins + chunks_in(g, x) =~= chunks_in(g, x));
        } else {
            assert(rst_in(g, x));
            assert(all_here(r)) by {
                reveal(streams_tied);
            }
        }
        assert(false);
    }
}

/// The limit on request streams was told, and is a full window past what was given back at least by half (RFC 9000 §4.6).
pub proof fn lemma_streams_left(c: SpecConn, t: Streams)
    requires
        clear(c),
        c.streams.streams == Some(t),
    ensures
        ({
            let (p, _, s) = logs(c);
            let (m, n) = (streams_limit(p, s, true), t.ids_spec().peer_opened_spec(true));
            &&& n <= m && p.initial_max_streams_bidi <= m
            &&& m > p.initial_max_streams_bidi ==> says_told(c, RecFrame::MaxStreams { bidi: true, max: m })
            &&& m == crate::codes::MAX_STREAMS_LIMIT || 2 * (m - n + t.peer_open(true).len()) >= p.initial_max_streams_bidi
        }),
        forall|x: u64| #[trigger] t.peer_open(true).contains(x) ==> x % 4 == 0 && x / 4 < t.ids_spec().peer_opened_spec(true) && !t.is_removed(x),
{
    lemma_tied(c);
    let (p, _, s) = logs(c);
    lemma_open_few(t, true);
    lemma_streams_told(t, true);
    assert(t.peer_limit(true) == streams_limit(p, s, true) && windows_tied(p, t)) by {
        reveal(streams_tied);
    }
    let q = Claim::Is(RecFrame::MaxStreams { bidi: true, max: streams_limit(p, s, true) });
    assert(t.marks_spec().has(q) ==> st_out(c.streams.streams, q) || st_got(c.streams.streams, q));
}

} // verus!
