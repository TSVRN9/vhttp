//! RFC 9000 §4.1, §13.3 at rest: why bytes of a stream that were never sent wait. A frame of the stream is in flight, or the connection has
//! less than a full piece of credit left while some stream's is, or `BUFFERS` other streams have the client's acknowledgements to wait for
//! (`lemma_new_why`). By the frames sent.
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
use crate::streams::{credit_short, flying_on, holders, holds_buffer, lemma_new_waits, lemma_no_room, lemma_reset_grounded, lemma_over_told, BUFFERS, ends_counted, tx_init, rst_in, Marks};

verus! {

/// Every frame that recovery holds or that was acknowledged is in the log.
#[verifier::opaque]
pub open spec fn logged(c: SpecConn) -> bool {
    forall|g: RecFrame| #[trigger] stays(c.ld, g) ==> in_log(c, g)
}

pub open spec fn in_log(c: SpecConn, g: RecFrame) -> bool {
    exists|i: int| 0 <= i < logs(c).2.len() && desc_spec(#[trigger] logs(c).2[i]) == Some(g)
}

/// A packet in flight has a frame with data of stream `id`.
pub open spec fn lofted(c: SpecConn, id: u64) -> bool {
    exists|g: RecFrame, o: nat| #[trigger] has_byte(g, id, o) && carry(c.ld.now_state(), Claim::Is(g))
}

/// The bytes sent on stream `id`, by the log.
pub open spec fn high_in(c: SpecConn, id: u64) -> nat {
    rfc_high(logs(c).2, id)
}

/// An offset a frame reaches is at most the largest.
pub proof fn lemma_high_ge(fs: Seq<SpecFrame>, id: u64, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        end_on(fs[i], id) <= rfc_high(fs, id),
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_high_ge(fs.drop_last(), id, i);
    }
}

/// A frame with byte `o` in the log.
proof fn lemma_byte_logged(c: SpecConn, g: RecFrame, id: u64, o: nat)
    requires
        logged(c),
        stays(c.ld, g),
        has_byte(g, id, o),
    ensures
        o < high_in(c, id),
{
    reveal(logged);
    let s = logs(c).2;
    let i = choose|i: int| 0 <= i < s.len() && desc_spec(#[trigger] s[i]) == Some(g);
    lemma_high_ge(s, id, i);
}

/// A reset that counts as sent stays.
proof fn lemma_has_stays(c: SpecConn, t: Streams, g: RecFrame)
    requires
        clear(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
        t.marks_spec().has(Claim::Is(g)),
        g is ResetStream,
    ensures
        stays(c.ld, g),
{
    let q = Claim::Is(g);
    assert(conn_out(c)(q) || conn_got(c)(q));
    assert(set_held(c.ld, conn_out(c), conn_got(c)));
    reveal(set_held);
}

/// A piece that rides is in flight, or waits.
#[verifier::spinoff_prover]
proof fn lemma_rider_up(r: LdRun, id: u64, p: (u64, u64)) -> (g: RecFrame)
    requires
        rides(r.now_state(), 2, (Some(id), p)),
        p.0 < p.1,
    ensures
        carry(r.now_state(), Claim::Is(g)),
        has_byte(g, id, p.0 as nat),
{
    reveal(rides);
    reveal(aloft);
    reveal(waits);
    let s = r.now_state();
    let k = (Some(id), p);
    if exists|x: int| 0 <= x < s.fl[2].len() && piece_in(#[trigger] s.fl[2][x], k) {
        let x = choose|x: int| 0 <= x < s.fl[2].len() && piece_in(#[trigger] s.fl[2][x], k);
        let fs = s.fl[2][x].frames;
        let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some(k);
        assert(bears(fs, Claim::Is(fs[i])));
        fs[i]
    } else {
        let v = s.v;
        let (b, j) = choose|b: int, j: int|
            0 <= b < v.backlog.len() && v.backlog[b].space == 2 && v.backlog[b].next <= j < v.backlog[b].records.len()
                && piece_in(#[trigger] v.backlog[b].records[j], k);
        let fs = v.backlog[b].records[j].frames;
        let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some(k);
        assert(bears(fs, Claim::Is(fs[i])));
        fs[i]
    }
}

proof fn lemma_flying_lofted(c: SpecConn, t: Streams, id: u64)
    requires
        clear(c),
        c.streams.streams == Some(t),
        flying_on(t, id),
        !t.send_reset(id),
    ensures
        lofted(c, id),
{
    let p = choose|p: (u64, u64)| #[trigger] t.tx_flight(id).contains(p) && p.0 < p.1;
    assert(rides(c.ld.now_state(), 2, (Some(id), p))) by {
        reveal(flown);
    }
    let g = lemma_rider_up(c.ld, id, p);
}

/// All that the streams count sent is in the log.
#[verifier::spinoff_prover]
proof fn lemma_ends_logged(c: SpecConn, t: Streams, id: u64)
    requires
        clear(c),
        logged(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
        t.ends_spec().contains_key(id),
    ensures
        t.ends_spec()[id] == high_in(c, id),
{
    lemma_tied(c);
    let s = logs(c).2;
    assert(ends_counted(t, s)) by {
        reveal(streams_tied);
    }
    reveal(end_counted);
    assert forall|i: int| 0 <= i < s.len() implies end_on(#[trigger] s[i], id) <= t.ends_spec()[id] by {
        assert(end_counted(t, s[i]));
    }
    lemma_high_le(s, id, t.ends_spec()[id]);
    if t.ends_spec()[id] > 0 {
        let o = (t.ends_spec()[id] - 1) as nat;
        lemma_sent_told(t, id, o);
        if reset_said(id, t.marks_spec()) {
            let (code, final_size) = choose|code: u64, final_size: u64| t.marks_spec().has(#[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
            let g = RecFrame::ResetStream { id, code, final_size };
            lemma_has_stays(c, t, g);
            reveal(logged);
            let i = choose|i: int| 0 <= i < s.len() && desc_spec(#[trigger] s[i]) == Some(g);
            assert(end_counted(t, s[i]));
            lemma_high_ge(s, id, i);
        } else if t.marks_spec().got.contains(byte(id, o)) {
            let g = lemma_mark_stays(c, t, byte(id, o));
            lemma_byte_logged(c, g, id, o);
        } else {
            let p = choose|p: (u64, u64)| #[trigger] t.tx_flight(id).contains(p) && p.0 <= o < p.1;
            assert(rides(c.ld.now_state(), 2, (Some(id), p))) by {
                reveal(flown);
            }
            let g = lemma_rider(c.ld, id, p, o);
            lemma_byte_logged(c, g, id, o);
        }
    }
}

/// So is their sum.
#[verifier::spinoff_prover]
proof fn lemma_used_logged(c: SpecConn, t: Streams)
    requires
        clear(c),
        logged(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
    ensures
        ends_sum(t.ends_spec()) <= rfc_high_all(logs(c).2),
{
    lemma_tied(c);
    t.lemma_send_limits();
    assert forall|k: u64| #[trigger] t.ends_spec().contains_key(k) && t.ends_spec()[k] > 0 implies t.ends_spec()[k] <= rfc_high(logs(c).2, k) by {
        lemma_ends_logged(c, t, k);
    }
    lemma_highs_ge(logs(c).2, t.ends_spec());
}

/// The credit the client gave stream `id`, and all, by its parameters `p`.
pub open spec fn credit_on(c: SpecConn, id: u64) -> u64 {
    let p = c.hs.peer_tp->0@;
    rfc_max_stream_data(logs(c).1, id, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni))
}

pub open spec fn credit_all(c: SpecConn) -> u64 {
    rfc_max_data(logs(c).1, c.hs.peer_tp->0@.initial_max_data)
}

/// The credit that the streams go by.
#[verifier::spinoff_prover]
pub proof fn lemma_credit_is(c: SpecConn, t: Streams, id: u64)
    requires
        clear(c),
        c.streams.streams == Some(t),
    ensures
        c.hs.peer_tp is Some,
        t.conn_send_spec().max_spec() == credit_all(c),
        t.conn_send_spec().used_spec() == ends_sum(t.ends_spec()),
        t.tx_part(id) matches Some(p) ==> p.max_spec() == credit_on(c, id) && t.ends_spec().contains_key(id) && t.ends_spec()[id] == p.sent_end_spec(),
{
    lemma_tied(c);
    reveal(streams_tied);
    t.lemma_send_limits();
    t.lemma_credit_said();
    let (g, p) = (logs(c).1, c.hs.peer_tp->0@);
    lemma_unfold_v_phase_spec(c);
    assert(conn_peer_inv(c));
    lemma_credits_limits(g, id, false, p.initial_max_data);
    lemma_credits_limits(g, id, false, tx_init(id, p.initial_max_stream_data_bidi_local, p.initial_max_stream_data_uni));
}

/// Stream `j` has bytes the client has yet to acknowledge: a packet in flight has some, or they are not sent.
pub open spec fn unpaid(v: SpecH3Server, j: u64) -> bool {
    lofted(v.conn, j) || v.v_emitted(j).len() > high_in(v.conn, j)
}

/// The streams of `js` do, each once, and none is `id`.
pub open spec fn unpaid_all(v: SpecH3Server, js: Seq<u64>, id: u64) -> bool {
    &&& js.len() >= BUFFERS && js.no_duplicates() && !js.contains(id)
    &&& forall|i: int| 0 <= i < js.len() ==> unpaid(v, #[trigger] js[i])
}

/// The connection's credit has no full piece left, and a stream has data in flight.
pub open spec fn pinched(c: SpecConn) -> bool {
    credit_all(c) - rfc_high_all(logs(c).2) < crate::ranges::FLOOR && exists|j: u64| #[trigger] lofted(c, j)
}

/// Why byte `high_in(id)` of what h3 emitted on stream `id` was not sent, though the client's credit has room for it.
pub open spec fn new_why(v: SpecH3Server, id: u64) -> bool {
    ||| cut_told(v.conn, id)
    ||| exists|g: RecFrame| #[trigger] got_once(v.conn, g) && has_end(g, id)
    ||| lofted(v.conn, id)
    ||| pinched(v.conn)
    ||| exists|js: Seq<u64>| #[trigger] unpaid_all(v, js, id)
}

#[verifier::spinoff_prover]
proof fn lemma_holders_unpaid(v: SpecH3Server, t: Streams, js: Seq<u64>, id: u64)
    requires
        clear(v.conn),
        logged(v.conn),
        v.conn.ld.now_state().v.space_gen[2] == 0,
        v.conn.streams.streams == Some(t),
        h3s_bytes_ok(v),
        forall|j: u64| #[trigger] v.v_emitted(j).len() <= VARINT_MAX,
        holders(t, js, id),
        js.len() >= BUFFERS,
    ensures
        unpaid_all(v, js, id),
{
    assert forall|i: int| 0 <= i < js.len() implies unpaid(v, #[trigger] js[i]) by {
        let j = js[i];
        assert(holds_buffer(t, j));
        if flying_on(t, j) {
            lemma_flying_lofted(v.conn, t, j);
        } else {
            lemma_ends_logged(v.conn, t, j);
            reveal(h3s_bytes_ok);
            assert(h3s_bytes_on(v, j));
            assert(t.wrote(j).len() <= v.v_emitted(j).len());
        }
    }
}

/// A connection that wrote something knows the client's transport parameters.
#[verifier::spinoff_prover]
pub proof fn lemma_new_tp(v: SpecH3Server, id: u64)
    requires
        clear(v.conn),
        h3s_bytes_ok(v),
        v.v_emitted(id).len() > 0,
    ensures
        v.conn.hs.peer_tp is Some,
{
    reveal(h3s_bytes_ok);
    assert(h3s_bytes_on(v, id));
    assert(v.conn.streams.streams == Some(v.conn.streams.streams->0));
    lemma_credit_is(v.conn, v.conn.streams.streams->0, id);
}

/// RFC 9000 §4.1, §13.3: of a connection at rest whose glue can write no more, bytes of a stream never sent, with the client's credit for
/// them, wait for the client.
#[verifier::spinoff_prover]
pub proof fn lemma_new_why(v: SpecH3Server, id: u64)
    requires
        clear(v.conn),
        logged(v.conn),
        v.conn.ld.now_state().v.space_gen[2] == 0,
        !v.conn.v_stream_backlog(),
        h3s_bytes_ok(v),
        !h3s_flush_due(v),
        forall|j: u64| #[trigger] v.v_emitted(j).len() <= VARINT_MAX,
        id % 4 == 0 || id % 4 == 3,
        high_in(v.conn, id) < v.v_emitted(id).len(),
        high_in(v.conn, id) < credit_on(v.conn, id),
        rfc_high_all(logs(v.conn).2) < credit_all(v.conn),
    ensures
        new_why(v, id),
{
    let c = v.conn;
    lemma_tied(c);
    lemma_unfold_v_stream_backlog(c);
    reveal(h3s_bytes_ok);
    assert(h3s_bytes_on(v, id));
    let m = v.v_emitted(id);
    let t = c.streams.streams->0;
    assert(c.streams.streams == Some(t));
    assert(tx_match(t, v.pending, m, id));
    if t.send_reset(id) || t.tx_part(id) is None && t.wrote(id).len() > 0 {
        lemma_over_told(t, id);
        if reset_said(id, t.marks_spec()) {
            lemma_cut(c, t, id);
        } else {
            let g = lemma_got_frame(c, t, Claim::End { id });
            assert(got_once(c, g) && has_end(g, id));
        }
    } else if flying_on(t, id) {
        lemma_flying_lofted(c, t, id);
    } else {
        lemma_credit_is(c, t, id);
        if t.tx_part(id) is Some {
            lemma_ends_logged(c, t, id);
        }
        if t.tx_part(id) is Some && t.ends_spec()[id] < t.wrote(id).len() {
            lemma_new_waits(t, id);
            lemma_used_logged(c, t);
            let j = choose|j: u64| #[trigger] flying_on(t, j);
            lemma_reset_grounded(t, j);
            lemma_flying_lofted(c, t, j);
            assert(pinched(c));
        } else {
            assert(t.wrote(id).len() < m.len());
            let i = choose|i: int| 0 <= i < v.pending.len() && (#[trigger] v.pending[i]).id == id;
            assert(!entry_goes(c, v.pending[i])) by {
                reveal(h3s_flush_due);
            }
            assert(t.send_room_spec(id) <= 0) by {
                lemma_unfold_v_send_room_spec(c, id);
            }
            let js = lemma_no_room(t, id);
            lemma_holders_unpaid(v, t, js, id);
        }
    }
}

} // verus!
