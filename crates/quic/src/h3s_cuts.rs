//! A request stream that delivered bytes, and on which nothing was written, was reset if its request is one in error, or excluded by our GOAWAY; and
//! at rest also if the client reset it (`lemma_left_cut`). Proof only.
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
use crate::h3_server_api::{entry_goes, h3s_bytes_ok, h3s_bytes_on, h3s_flush_due, h3s_held_at};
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

use crate::api_spec::h3s_view::SpecH3Server as View;
use crate::h3s_quits::{asks_none, h3s_quits_ok, not_left};
use crate::h3s_rxall::{h3s_read, h3s_read_on, h3s_rx_ok, open_fits, rx_fed, rx_over};
use crate::recv_stream::{data_of, SpecStreamEvent};
use crate::recv_stream::{event_views, recv_inv, recv_ready, terminal};
use crate::streams::{all_here, rx_of};
use h3::api_spec::h3_vocab::v_rejected_id;

verus! {

/// What HTTP/3 was fed of stream `x`.
pub open spec fn fed_of(v: View, x: u64) -> Seq<SpecStreamEvent> {
    match v.conn.streams.streams {
        Some(s) => rx_fed(v.conn, s, Seq::empty(), x),
        None => Seq::empty(),
    }
}

/// A reason to reset request stream `x`: its bytes, so far as read, end in an error, or the client reset it.
pub open spec fn cut_due(v: View, x: u64) -> bool {
    ||| h3::conn::req_err(v.v_heard(x), h3s_read(v, x).1) is Some
    ||| fed_of(v, x).len() > 0 && fed_of(v, x).last() is Reset
}

/// A request still held for the application has no error in the bytes read of it: h3 takes no response to a stream in error (`open_fits`).
#[verifier::spinoff_prover]
pub proof fn lemma_held_whole(v: View, x: u64)
    requires
        x % 4 == 0,
        h3s_held_at(v.h3, v.held, None),
        h3s_rx_ok(v),
        !v.h3.v_closed(),
        v.conn.streams.streams is Some,
        v.held.contains_key(x),
        v.v_heard(x) == data_of(fed_of(v, x)),
    ensures
        h3::conn::req_err(v.v_heard(x), h3s_read(v, x).1) is None,
{
    hide(h3::request::rfc_request_stream);
    let s = v.conn.streams.streams->0;
    assert(v.h3.v_req_answerable(x)) by {
        reveal(h3s_held_at);
    }
    lemma_answerable_open(v, s, x);
}

/// h3's stream `x`, still to be answered, fed the events `f`, meets `open_fits`.
#[verifier::spinoff_prover]
proof fn lemma_answerable_open(v: View, s: Streams, x: u64)
    requires
        x % 4 == 0,
        h3s_rx_ok(v),
        !v.h3.v_closed(),
        v.conn.streams.streams == Some(s),
        v.h3.v_req_answerable(x),
    ensures
        fed_of(v, x).len() > 0 && !(fed_of(v, x).last() is Reset),
        h3::conn::req_err(data_of(fed_of(v, x)), rx_over(fed_of(v, x))) is None,
{
    hide(h3::request::rfc_request_stream);
    assert(h3s_read_on(v, s, x)) by {
        reveal(h3s_rx_ok);
    }
    assert(open_fits(v.h3, fed_of(v, x), x));
}

/// Then we reset it, unless there was an answer: one that delivered its FIN alone too (RFC 9114 §4.1.2).
pub proof fn lemma_left_cut(v: View, x: u64)
    requires
        h3s_quits_ok(v),
        h3s_rx_ok(v),
        !v.h3.v_closed(),
        v.conn.streams.streams is Some,
        x % 4 == 0,
        v.v_heard(x).len() > 0 || h3s_read(v, x).1,
        v.v_heard(x) == data_of(fed_of(v, x)),
        v.v_emitted(x).len() == 0,
        cut_due(v, x),
    ensures
        v.conn.streams.streams->0.send_reset(x),
{
    let s = v.conn.streams.streams->0;
    assert(not_left(v, s, x)) by {
        reveal(h3s_quits_ok);
    }
    assert(h3s_read_on(v, s, x)) by {
        reveal(h3s_rx_ok);
    }
    let f = fed_of(v, x);
    assert(open_fits(v.h3, f, x));
}

/// So too one our GOAWAY turned away (RFC 9114 §5.2): h3 accepted none so high, so it is not one it still holds to answer.
#[verifier::spinoff_prover]
pub proof fn lemma_left_rejected(v: View, x: u64)
    requires
        h3s_quits_ok(v),
        h3s_rx_ok(v),
        h3::api::h3_ctrl_ok(v.h3),
        !v.h3.v_closed(),
        v.conn.streams.streams is Some,
        x % 4 == 0,
        v.v_heard(x).len() > 0,
        v.v_emitted(x).len() == 0,
        v_rejected_id(v.h3, x),
    ensures
        v.conn.streams.streams->0.send_reset(x),
{
    let s = v.conn.streams.streams->0;
    assert(not_left(v, s, x)) by {
        reveal(h3s_quits_ok);
    }
    assert(h3s_read_on(v, s, x)) by {
        reveal(h3s_rx_ok);
    }
    assert(open_fits(v.h3, fed_of(v, x), x));
    reveal(h3::api::h3_ctrl_ok);
}

/// The client reset stream `x`: at rest HTTP/3 was fed that, or had all its bytes and their end.
pub proof fn lemma_reset_fed(v: View, x: u64)
    requires
        clear(v.conn),
        v.conn.streams.streams is Some,
        v.conn.streams.events.len() == 0,
        !v.conn.v_stream_backlog(),
        rst_in(logs(v.conn).1, x),
    ensures
        rx_over(fed_of(v, x)),
        fed_of(v, x).last() is Reset || h3s_read(v, x).1,
{
    lemma_tied(v.conn);
    let s = v.conn.streams.streams->0;
    assert(all_here(s.rx_spec(x))) by {
        reveal(streams_tied);
    }
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_stream_backlog(v.conn);
    crate::h3s_rest::lemma_part_rests(v.conn, x);
    let e = Seq::<SpecStreamEvent>::empty();
    let r = s.rx_spec(x);
    assert(rx_of(e, x) =~= e);
    assert(event_views(v.conn.streams.events) =~= e);
    assert(rx_fed(v.conn, s, e, x) =~= r.events);
    assert(terminal(r.state));
}

} // verus!
