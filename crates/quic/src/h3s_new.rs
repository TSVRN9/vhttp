//! RFC 9000 §4.1, §13.3 at rest: why bytes of a stream that were never sent wait, by the frames sent and what was acknowledged of them
//! (`lemma_new_why`). Fewer than a full piece may go, behind `MAX_FLUSH` short pieces; or `MAX_SEND_RANGES` runs were acknowledged out of
//! order; or a whole queue of bytes was sent past the first not acknowledged; each with that first byte in flight. Or the connection has
//! credit for less than a full piece and another stream waits behind its short pieces; or `BUFFERS` other streams have bytes the client has
//! yet to acknowledge.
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
pub(crate) proof fn lemma_has_stays(c: SpecConn, t: Streams, g: RecFrame)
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
proof fn lemma_rider_up(r: LdRun, id: u64, p: (u64, u64), o: nat) -> (g: RecFrame)
    requires
        rides(r.now_state(), 2, (Some(id), p)),
        p.0 <= o < p.1,
    ensures
        carry(r.now_state(), Claim::Is(g)),
        has_byte(g, id, o),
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
    let g = lemma_rider_up(c.ld, id, p, p.0 as nat);
}

/// All that the streams count sent is in the log.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ends_logged(c: SpecConn, t: Streams, id: u64)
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

/// The client's credit has no room for the next byte of stream `j`, or of the connection's (RFC 9000 §4.1).
pub open spec fn uncredited(c: SpecConn, j: u64) -> bool {
    credit_on(c, j) <= high_in(c, j) || credit_all(c) <= rfc_high_all(logs(c).2)
}

/// Stream `j` has bytes the client has yet to acknowledge: a packet in flight has some, or they are not sent, for want of its credit, the
/// last piece of the connection's behind a stream's short pieces (`pinched_by`).
pub open spec fn unpaid(v: SpecH3Server, j: u64) -> bool {
    lofted(v.conn, j) || v.v_emitted(j).len() > high_in(v.conn, j) && (uncredited(v.conn, j) || exists|i: u64| #[trigger] pinched_by(v, i))
}

/// Bytes in flight are lofted.
proof fn lemma_flies_lofted(c: SpecConn, id: u64, o: nat)
    requires
        flies(c, id, o),
    ensures
        lofted(c, id),
{
}

/// A stream with bytes written and not sent, and none in flight, is out of the client's credit: every other reason to wait has bytes of it in flight.
#[verifier::spinoff_prover]
proof fn lemma_holder_uncredited(v: SpecH3Server, t: Streams, id: u64)
    requires
        told_all(v.conn, t),
        t.wf() && t.tx_clear(),
        logged(v.conn),
        h3s_bytes_ok(v),
        forall|j: u64| #[trigger] v.v_emitted(j).len() <= VARINT_MAX,
        !t.send_reset(id),
        t.tx_part(id) is Some,
        t.ends_spec()[id] < t.wrote(id).len(),
    ensures
        lofted(v.conn, id) || uncredited(v.conn, id) || exists|i: u64| #[trigger] pinched_by(v, i),
{
    let c = v.conn;
    if !uncredited(c, id) {
        lemma_credit_is(c, t, id);
        lemma_ends_logged(c, t, id);
        lemma_used_logged(c, t);
        lemma_part_says(t, id);
        let p = t.tx_part(id)->0;
        let (s, j) = lemma_new_waits(t, id);
        if shorts_wait(t, id) && left_of(t, p) < FLOOR {
            lemma_shorts_on(c, t, id);
            lemma_flies_lofted(c, id, p.acked_point_spec() as nat);
        } else if p.gaps_full(s) && p.acked_point_spec() < p.sent_end_spec() {
            lemma_base_on(c, t, id, p);
            lemma_flies_lofted(c, id, p.acked_point_spec() as nat);
        } else {
            // stream `j` is behind its short pieces, and the connection has less than a piece left
            lemma_shorts_on(c, t, j);
            lemma_part_says(t, j);
            lemma_ends_logged(c, t, j);
            assert(t.wrote(j).len() <= v.v_emitted(j).len()) by {
                reveal(h3s_bytes_ok);
                assert(h3s_bytes_on(v, j));
            }
            assert(pinched_by(v, j));
        }
    }
}

/// The streams of `js` do, each once, and none is `id`.
pub open spec fn unpaid_all(v: SpecH3Server, js: Seq<u64>, id: u64) -> bool {
    &&& js.len() >= BUFFERS && js.no_duplicates() && !js.contains(id)
    &&& forall|i: int| 0 <= i < js.len() ==> unpaid(v, #[trigger] js[i])
}

/// The client acknowledged byte `o` of stream `id`.
pub open spec fn byte_heard(c: SpecConn, id: u64, o: nat) -> bool {
    acked_once(c.ld, c.ld.steps.len() as int, byte(id, o))
}

/// It is in flight, and the client never acknowledged it.
pub open spec fn flies(c: SpecConn, id: u64, o: nat) -> bool {
    &&& exists|g: RecFrame| #[trigger] has_byte(g, id, o) && carry(c.ld.now_state(), Claim::Is(g))
    &&& !byte_heard(c, id, o)
}

/// The bytes `q` of stream `id` were sent in one frame.
pub open spec fn sent_piece(c: SpecConn, id: u64, q: (u64, u64)) -> bool {
    exists|t: int, fin: bool| 0 <= t < c.ld.steps.len() && #[trigger] sent_it(c.ld, t, Claim::Is(RecFrame::Stream { id, off: q.0, len: (q.1 - q.0) as u16, fin }))
}

/// Byte `o` of stream `id` flies, and `ps` are `MAX_FLUSH` pieces of the stream shorter than `FLOOR`, in order, each with an end past it.
pub open spec fn shorts_on(c: SpecConn, id: u64, ps: Seq<(u64, u64)>, o: nat) -> bool {
    &&& ps.len() == MAX_FLUSH && flies(c, id, o)
    &&& forall|i: int| 0 <= i < ps.len() ==> sent_piece(c, id, #[trigger] ps[i]) && o < ps[i].1 && 0 < ps[i].1 - ps[i].0 < FLOOR
    &&& forall|i: int, j: int| 0 <= i < j < ps.len() ==> #[trigger] ps[i].1 <= #[trigger] ps[j].0
}

/// ... and each of `s`, past it, begins a run of bytes acknowledged: `MAX_SEND_RANGES` runs.
pub open spec fn gaps_on(c: SpecConn, id: u64, s: Seq<nat>, o: nat) -> bool {
    &&& s.len() == MAX_SEND_RANGES && flies(c, id, o)
    &&& forall|i: int| 0 <= i < s.len() ==> o < #[trigger] s[i] < high_in(c, id) && byte_heard(c, id, s[i]) && !byte_heard(c, id, (s[i] - 1) as nat)
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
}

/// ... and more than a whole queue less `FLOOR` bytes were sent from it on.
pub open spec fn full_on(c: SpecConn, id: u64, o: nat) -> bool {
    flies(c, id, o) && high_in(c, id) - o > STREAM_SEND_CAP - FLOOR
}

/// How many bytes h3 emitted on stream `id` and we never sent the client's credit has room for.
pub open spec fn left_in(v: SpecH3Server, id: u64) -> int {
    let h = high_in(v.conn, id);
    let (x, y, z) = (v.v_emitted(id).len() - h, credit_on(v.conn, id) - h, credit_all(v.conn) - rfc_high_all(logs(v.conn).2));
    if x <= y && x <= z { x } else if y <= z { y } else { z }
}

/// The connection's credit has no full piece left, and stream `j` waits behind its short pieces.
pub open spec fn pinched_by(v: SpecH3Server, j: u64) -> bool {
    &&& credit_all(v.conn) - rfc_high_all(logs(v.conn).2) < FLOOR && high_in(v.conn, j) < v.v_emitted(j).len()
    &&& exists|ps: Seq<(u64, u64)>, o: nat| #[trigger] shorts_on(v.conn, j, ps, o)
}

/// Why byte `high_in(id)` of what h3 emitted on stream `id` was not sent, though the client's credit has room for it.
pub open spec fn new_why(v: SpecH3Server, id: u64) -> bool {
    ||| cut_told(v.conn, id)
    ||| exists|g: RecFrame| #[trigger] got_once(v.conn, g) && has_end(g, id)
    ||| left_in(v, id) < FLOOR && exists|ps: Seq<(u64, u64)>, o: nat| #[trigger] shorts_on(v.conn, id, ps, o)
    ||| exists|s: Seq<nat>, o: nat| #[trigger] gaps_on(v.conn, id, s, o)
    ||| exists|o: nat| #[trigger] full_on(v.conn, id, o)
    ||| exists|j: u64| #[trigger] pinched_by(v, j)
    ||| exists|js: Seq<u64>| #[trigger] unpaid_all(v, js, id)
}

/// `clear`, with all that recovery had to report reported.
pub open spec fn told_all(c: SpecConn, t: Streams) -> bool {
    clear(c) && c.ld.now_state().v.space_gen[2] == 0 && !crate::api::recovery::rec_has_backlog(c.ld.now_state().v) && c.streams.streams == Some(t)
}

/// The part's record of what was acknowledged is the client's.
#[verifier::spinoff_prover]
proof fn lemma_heard_is(c: SpecConn, t: Streams, id: u64, p: SendStream, o: nat)
    requires
        told_all(c, t),
        part_says(t, id, p),
        !crate::send_stream::is_reset(p.state()),
    ensures
        byte_heard(c, id, o) == p.ackd(o),
{
    let q = byte(id, o);
    let r = c.ld;
    if byte_heard(c, id, o) {
        lemma_caught_all(r, Some(t), q);
        assert(t.marks_spec().heard.contains(q));
    }
    if p.ackd(o) {
        assert(t.marks_spec().got.contains(q));
        assert(conn_got(c)(q));
        assert(set_held(r, conn_out(c), conn_got(c)));
        reveal(set_held);
    }
}

/// The first byte not acknowledged flies.
#[verifier::spinoff_prover]
proof fn lemma_base_on(c: SpecConn, t: Streams, id: u64, p: SendStream)
    requires
        told_all(c, t),
        part_says(t, id, p),
        !crate::send_stream::is_reset(p.state()),
        !t.send_reset(id),
        p.acked_point_spec() < p.sent_end_spec(),
    ensures
        flies(c, id, p.acked_point_spec() as nat),
{
    let o = p.acked_point_spec() as nat;
    let q = p.lemma_base_flies();
    lemma_heard_is(c, t, id, p, o);
    assert(t.tx_flight(id).contains(q));
    assert(rides(c.ld.now_state(), 2, (Some(id), q))) by {
        reveal(flown);
    }
    let g = lemma_rider_up(c.ld, id, q, o);
}

#[verifier::spinoff_prover]
proof fn lemma_shorts_on(c: SpecConn, t: Streams, id: u64)
    requires
        told_all(c, t),
        t.wf() && t.tx_clear(),
        shorts_wait(t, id),
    ensures
        shorts_on(c, id, t.tx_part(id)->0.shorts(), t.tx_part(id)->0.acked_point_spec() as nat),
{
    lemma_part_says(t, id);
    let p = t.tx_part(id)->0;
    let ps = p.shorts();
    lemma_base_on(c, t, id, p);
    assert forall|i: int| 0 <= i < ps.len() implies sent_piece(c, id, #[trigger] ps[i]) && 0 < ps[i].1 - ps[i].0 < FLOOR by {
        let q = ps[i];
        assert(p.shorts().contains(q));
        assert(cut_said(id, q, t.marks_spec()));
        let fin = choose|fin: bool| t.marks_spec().all.contains(#[trigger] is(RecFrame::Stream { id, off: q.0, len: (q.1 - q.0) as u16, fin }));
        let k = is(RecFrame::Stream { id, off: q.0, len: (q.1 - q.0) as u16, fin });
        assert(st_all(Some(t), k));
        assert(all_sent(c.ld, Some(t))) by {
            reveal(caught);
        }
        reveal(all_sent);
        let n = choose|n: int| 0 <= n < c.ld.steps.len() && #[trigger] sent_it(c.ld, n, k);
        assert(sent_it(c.ld, n, Claim::Is(RecFrame::Stream { id, off: q.0, len: (q.1 - q.0) as u16, fin })));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_gaps_on(c: SpecConn, t: Streams, id: u64, p: SendStream, s: Seq<nat>)
    requires
        told_all(c, t),
        logged(c),
        part_says(t, id, p),
        !crate::send_stream::is_reset(p.state()),
        !t.send_reset(id),
        p.acked_point_spec() < p.sent_end_spec(),
        p.gaps_full(s),
    ensures
        gaps_on(c, id, s, p.acked_point_spec() as nat),
{
    lemma_base_on(c, t, id, p);
    lemma_ends_logged(c, t, id);
    assert forall|i: int| 0 <= i < s.len() implies p.acked_point_spec() < #[trigger] s[i] < high_in(c, id) && byte_heard(c, id, s[i]) && !byte_heard(
        c,
        id,
        (s[i] - 1) as nat,
    ) by {
        lemma_heard_is(c, t, id, p, s[i]);
        lemma_heard_is(c, t, id, p, (s[i] - 1) as nat);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_holders_unpaid(v: SpecH3Server, t: Streams, js: Seq<u64>, id: u64)
    requires
        told_all(v.conn, t),
        t.wf() && t.tx_clear(),
        logged(v.conn),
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
            lemma_holder_uncredited(v, t, j);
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

/// A write waits, with fewer than `FLOOR` bytes of the stream written and not sent: its queue is full, or `BUFFERS` others hold theirs.
#[verifier::spinoff_prover]
proof fn lemma_room_why(v: SpecH3Server, t: Streams, id: u64)
    requires
        told_all(v.conn, t),
        t.wf() && t.tx_clear() && !t.stream_backlog_spec(),
        logged(v.conn),
        h3s_bytes_ok(v),
        !h3s_flush_due(v),
        forall|j: u64| #[trigger] v.v_emitted(j).len() <= VARINT_MAX,
        !t.send_reset(id),
        t.wrote(id).len() < v.v_emitted(id).len(),
        t.tx_part(id) is Some ==> t.wrote(id).len() - t.ends_spec()[id] < FLOOR,
    ensures
        new_why(v, id),
{
    let c = v.conn;
    reveal(h3s_bytes_ok);
    assert(h3s_bytes_on(v, id));
    assert(tx_match(t, v.pending, v.v_emitted(id), id));
    let i = choose|i: int| 0 <= i < v.pending.len() && (#[trigger] v.pending[i]).id == id;
    assert(!entry_goes(c, v.pending[i])) by {
        reveal(h3s_flush_due);
    }
    assert(t.send_room_spec(id) <= 0) by {
        lemma_unfold_v_send_room_spec(c, id);
    }
    let js = lemma_no_room(t, id);
    if js.len() >= BUFFERS {
        lemma_holders_unpaid(v, t, js, id);
    } else {
        lemma_part_says(t, id);
        let p = t.tx_part(id)->0;
        lemma_base_on(c, t, id, p);
        lemma_ends_logged(c, t, id);
        assert(full_on(c, id, p.acked_point_spec() as nat));
    }
}

/// Bytes written and not sent wait.
#[verifier::spinoff_prover]
proof fn lemma_sent_why(v: SpecH3Server, t: Streams, id: u64)
    requires
        told_all(v.conn, t),
        t.wf() && t.tx_clear() && !t.stream_backlog_spec(),
        logged(v.conn),
        h3s_bytes_ok(v),
        !h3s_flush_due(v),
        forall|j: u64| #[trigger] v.v_emitted(j).len() <= VARINT_MAX,
        !t.send_reset(id),
        t.tx_part(id) is Some,
        t.ends_spec()[id] < t.wrote(id).len(),
        high_in(v.conn, id) < credit_on(v.conn, id),
        rfc_high_all(logs(v.conn).2) < credit_all(v.conn),
    ensures
        new_why(v, id),
{
    let c = v.conn;
    lemma_credit_is(c, t, id);
    lemma_ends_logged(c, t, id);
    lemma_used_logged(c, t);
    lemma_part_says(t, id);
    let p = t.tx_part(id)->0;
    let (s, j) = lemma_new_waits(t, id);
    assert(t.wrote(id).len() <= v.v_emitted(id).len()) by {
        reveal(h3s_bytes_ok);
        assert(h3s_bytes_on(v, id));
    }
    if shorts_wait(t, id) && left_of(t, p) < FLOOR {
        lemma_shorts_on(c, t, id);
        if left_in(v, id) >= FLOOR {
            lemma_room_why(v, t, id);
        }
    } else if p.gaps_full(s) && p.acked_point_spec() < p.sent_end_spec() {
        lemma_gaps_on(c, t, id, p, s);
    } else {
        lemma_shorts_on(c, t, j);
        lemma_part_says(t, j);
        lemma_ends_logged(c, t, j);
        assert(t.wrote(j).len() <= v.v_emitted(j).len()) by {
            reveal(h3s_bytes_ok);
            assert(h3s_bytes_on(v, j));
        }
        assert(pinched_by(v, j));
    }
}

/// RFC 9000 §4.1, §13.3: of a connection at rest whose glue can write no more, bytes of a stream never sent, with the client's credit for
/// them, wait for the client.
#[verifier::spinoff_prover]
pub proof fn lemma_new_why(v: SpecH3Server, id: u64)
    requires
        clear(v.conn),
        logged(v.conn),
        v.conn.ld.now_state().v.space_gen[2] == 0,
        !crate::api::recovery::rec_has_backlog(v.conn.ld.now_state().v),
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
    } else if t.tx_part(id) is Some && t.ends_spec()[id] < t.wrote(id).len() {
        lemma_sent_why(v, t, id);
    } else {
        if t.tx_part(id) is Some {
            lemma_part_says(t, id);
            lemma_ends_logged(c, t, id);
        }
        lemma_room_why(v, t, id);
    }
}

} // verus!
