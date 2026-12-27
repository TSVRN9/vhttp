//! RFC 9114 §4.1 at rest: why an answer waits that HTTP/3 emitted and the connection did not take (`lemma_queued_why`), and that a stream the
//! client asked us to stop is stopped (`lemma_stop_heard`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::conn::conn_inv;
use crate::api_spec::conn_flown::flown;
use crate::api_spec::conn_held::held;
use crate::api_spec::conn_marks::{conn_got, conn_out, st_got, st_out};
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::conn_vocab::unfold::*;
use crate::api_spec::ld_held::{acked_once, acks_rec, aloft, bears, carry, waits, Claim};
use crate::api_spec::ld_run::*;
use crate::api_spec::ld_set::set_held;
use crate::api_spec::grants::{end_on, stream_of};
use crate::frame::SpecFrame;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::h3_server_api::{entry_goes, h3s_bytes_ok, h3s_bytes_on, h3s_flush_due};
use crate::h3s_credit::*;
use crate::h3s_tx::{fin_waits, tx_done, tx_entry, tx_match};
use crate::recovery::riding::{piece_in, rides};
use crate::recovery::spaces::desc_piece;
use crate::rfc_close::streams_tied;
use crate::rfc_conn::q_tied;
use crate::sent::RecFrame;
use crate::streams::{byte, end_counted, lemma_end_told, lemma_ends_wrote, lemma_sent_told, all_got, lemma_reset_told, reset_said, Streams};
use wire::varint::VARINT_MAX;

use crate::api_spec::conn_vocab::unfold::*;
use crate::api_spec::grants::*;
use crate::conn::{conn_peer_inv, sent_frames};
use crate::rec_frames::desc_spec;
use crate::rfc_conn::log_frames;
use crate::h3s_sent::*;
use crate::api_spec::conn_marks::{st_all, st_took};
use crate::api_spec::ld_caught::{all_sent, caught, lemma_caught_all, sent_it};
use crate::ranges::{FLOOR, MAX_FLUSH};
use crate::send_stream::{SendStream, MAX_SEND_RANGES, STREAM_SEND_CAP};
use crate::streams::{cut_said, cuts_said, flying_on, holders, holds_buffer, is, left_of, lemma_new_waits, lemma_no_room, lemma_over_told, lemma_part_says, part_says, queue_full, shorts_wait, tx_known, tx_told, BUFFERS, ends_counted, tx_init, rst_in, Marks};

use crate::h3s_new::*;
use crate::rec_frames::descs;
use crate::streams::{ends_up, lemma_coded, lemma_no_room_cut, reset_got, stop_met, stop_asked};

verus! {

/// The client acknowledged the end of stream `id`.
pub open spec fn end_heard(c: SpecConn, id: u64) -> bool {
    exists|g: RecFrame| #[trigger] got_once(c, g) && has_end(g, id)
}

/// We reset request stream `id`: the client was told, or it acknowledged the stream's end.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_heard(c: SpecConn, t: Streams, id: u64)
    requires
        clear(c),
        c.streams.streams == Some(t),
        id % 4 == 0,
        t.send_reset(id),
    ensures
        cut_told(c, id) || end_heard(c, id),
{
    lemma_tied(c);
    lemma_over_told(t, id);
    if reset_said(id, t.marks_spec()) {
        lemma_cut(c, t, id);
    } else {
        let g = lemma_got_frame(c, t, Claim::End { id });
        assert(got_once(c, g) && has_end(g, id));
    }
}

/// RFC 9000 §3.5: so it is when the client asked us to stop sending there.
#[verifier::spinoff_prover]
pub proof fn lemma_stop_heard(c: SpecConn, id: u64)
    requires
        clear(c),
        id % 4 == 0,
        stop_asked(logs(c).1, id),
        c.streams.streams is Some,
    ensures
        cut_told(c, id) || end_heard(c, id),
{
    lemma_tied(c);
    let t = c.streams.streams->0;
    assert(stop_met(t, id)) by {
        reveal(streams_tied);
    }
    let m = t.marks_spec();
    if t.send_reset(id) {
        lemma_cut_heard(c, t, id);
    } else if reset_got(id, m) {
        let (code, final_size) = choose|code: u64, final_size: u64| m.got.contains(#[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
        assert(m.has(crate::streams::is(RecFrame::ResetStream { id, code, final_size })));
        lemma_cut(c, t, id);
    } else {
        let g = lemma_got_frame(c, t, Claim::End { id });
        assert(got_once(c, g) && has_end(g, id));
    }
}

/// A RESET_STREAM in the log is of a stream we reset.
proof fn lemma_logged_cut(c: SpecConn, t: Streams, id: u64)
    requires
        clear(c),
        c.streams.streams == Some(t),
        rst_in(logs(c).2, id),
    ensures
        t.send_reset(id),
{
    lemma_tied(c);
    let s = logs(c).2;
    let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
    assert(ends_counted(t, s)) by {
        reveal(streams_tied);
    }
    assert(end_counted(t, s[i]));
    reveal(end_counted);
}

/// The answer on request stream `i` is not all sent, and we did not reset it: nor did the client ask us to stop, or it had all of it.
pub open spec fn half_sent(v: SpecH3Server, i: u64) -> bool {
    &&& i % 4 == 0 && high_in(v.conn, i) < v.v_emitted(i).len()
    &&& !rst_in(logs(v.conn).2, i)
    &&& stop_asked(logs(v.conn).1, i) ==> cut_told(v.conn, i) || end_heard(v.conn, i)
}

/// Why an answer waits: one is `half_sent`, or `BUFFERS` streams have bytes the client has yet to acknowledge.
pub open spec fn queued_why(v: SpecH3Server) -> bool {
    ||| exists|i: u64| #[trigger] half_sent(v, i)
    ||| exists|js: Seq<u64>, i: u64| #[trigger] unpaid_all(v, js, i)
}

/// What h3 emitted on stream `i` of the first entry that waits is not all written.
#[verifier::spinoff_prover]
proof fn lemma_front(v: SpecH3Server, t: Streams) -> (i: u64)
    requires
        clear(v.conn),
        h3s_bytes_ok(v),
        !h3s_flush_due(v),
        v.pending.len() > 0,
        v.conn.streams.streams == Some(t),
        forall|j: u64| #[trigger] v.v_emitted(j).len() <= VARINT_MAX,
    ensures
        t.send_room_spec(i) <= 0,
        t.send_reset(i) || t.wrote(i).len() < v.v_emitted(i).len(),
{
    let c = v.conn;
    let e = v.pending[0];
    reveal(h3s_bytes_ok);
    assert(h3s_bytes_on(v, e.id));
    assert(tx_match(t, v.pending, v.v_emitted(e.id), e.id));
    assert(tx_entry(t, v.v_emitted(e.id), e));
    assert(!entry_goes(c, e)) by {
        reveal(h3s_flush_due);
    }
    lemma_unfold_v_send_room_spec(c, e.id);
    e.id
}

/// Answers wait only for a reason.
#[verifier::spinoff_prover]
pub proof fn lemma_queued_why(v: SpecH3Server)
    requires
        clear(v.conn),
        logged(v.conn),
        v.conn.ld.now_state().v.space_gen[2] == 0,
        !crate::api::recovery::rec_has_backlog(v.conn.ld.now_state().v),
        !v.conn.v_stream_backlog(),
        h3s_bytes_ok(v),
        !h3s_flush_due(v),
        v.pending.len() > 0,
        v.conn.streams.streams is Some,
        forall|j: u64| #[trigger] v.v_emitted(j).len() <= VARINT_MAX,
        forall|j: u64| j % 4 != 0 && j != 3 ==> (#[trigger] v.v_emitted(j)).len() == 0,
        v.v_emitted(3).len() < FLOOR,
    ensures
        queued_why(v),
{
    let c = v.conn;
    let t = c.streams.streams->0;
    lemma_tied(c);
    lemma_unfold_v_stream_backlog(c);
    let i = lemma_front(v, t);
    if t.send_reset(i) {
        let js = lemma_no_room_cut(t, i);
        lemma_holders_unpaid(v, t, js, i);
    } else if t.tx_part(i) is Some {
        lemma_credit_is(c, t, i);
        lemma_ends_wrote(t, i);
        lemma_ends_logged(c, t, i);
        if i == 3 {
            let js = lemma_no_room(t, i);
            lemma_holders_unpaid(v, t, js, i);
        } else {
            if rst_in(logs(c).2, i) {
                lemma_logged_cut(c, t, i);
            }
            if stop_asked(logs(c).1, i) {
                lemma_stop_heard(c, i);
            }
            assert(half_sent(v, i));
        }
    } else {
        let js = lemma_no_room(t, i);
        lemma_holders_unpaid(v, t, js, i);
    }
}

} // verus!
