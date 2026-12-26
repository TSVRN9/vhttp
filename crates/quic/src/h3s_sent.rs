//! RFC 9000 §13.3 at rest: of an open connection that owes no frame, each byte sent on a stream, and its end, is in a packet in flight or in
//! one acknowledged, or the client was told of our RESET_STREAM (`lemma_byte_kept`, `lemma_end_kept`). By the frames sent.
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

verus! {

/// Descriptor `g` is of a STREAM frame with byte `o` of stream `id`.
pub open spec fn has_byte(g: RecFrame, id: u64, o: nat) -> bool {
    g matches RecFrame::Stream { id: d, off, len, .. } && d == id && off <= o < off + len
}

/// ... or with its end.
pub open spec fn has_end(g: RecFrame, id: u64) -> bool {
    g matches RecFrame::Stream { id: d, fin, .. } && d == id && fin
}

/// A frame of descriptor `g` is in a packet that recovery holds, or was in one acknowledged.
pub open spec fn stays(r: LdRun, g: RecFrame) -> bool {
    carry(r.now_state(), Claim::Is(g)) || acked_once(r, r.steps.len() as int, Claim::Is(g))
}

/// The client was told of our RESET_STREAM for stream `id`.
pub open spec fn cut_told(c: SpecConn, id: u64) -> bool {
    exists|code: u64, final_size: u64| #[trigger] says_told(c, RecFrame::ResetStream { id, code, final_size })
}

pub open spec fn answers(g: RecFrame, q: Claim) -> bool {
    match q {
        Claim::Byte { id, at } => at >= 0 && has_byte(g, id, at as nat),
        Claim::End { id } => has_end(g, id),
        _ => false,
    }
}

proof fn lemma_bearer(fs: Seq<RecFrame>, q: Claim) -> (g: RecFrame)
    requires
        bears(fs, q),
        q is Byte || q is End,
    ensures
        bears(fs, Claim::Is(g)),
        answers(g, q),
{
    let i = match q {
        Claim::Byte { id, at } => choose|i: int|
            0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Stream { id: d, off, len, .. } && d == id && off <= at < off + len),
        Claim::End { id } => choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Stream { id: d, fin, .. } && d == id && fin),
        _ => 0,
    };
    assert(fs.contains(fs[i]));
    fs[i]
}

/// What holds a claim on a byte or an end is a frame.
proof fn lemma_stays(r: LdRun, q: Claim) -> (g: RecFrame)
    requires
        carry(r.now_state(), q) || acked_once(r, r.steps.len() as int, q),
        q is Byte || q is End,
    ensures
        stays(r, g),
        answers(g, q),
{
    let s = r.now_state();
    if aloft(s, q) {
        reveal(aloft);
        let x = choose|x: int| 0 <= x < s.fl[2].len() && bears((#[trigger] s.fl[2][x]).frames, q);
        lemma_bearer(s.fl[2][x].frames, q)
    } else if waits(s.v, q) {
        reveal(waits);
        let v = s.v;
        let (i, j) = choose|i: int, j: int|
            0 <= i < v.backlog.len() && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
                && bears((#[trigger] v.backlog[i].records[j]).frames, q);
        lemma_bearer(v.backlog[i].records[j].frames, q)
    } else {
        reveal(acked_once);
        let (t, x) = choose|t: int, x: int| 0 <= t < r.steps.len() && #[trigger] acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, q);
        lemma_bearer(r.at(t).fl[2][x].frames, q)
    }
}

/// A piece that rides has a frame.
pub(crate) proof fn lemma_rider(r: LdRun, id: u64, p: (u64, u64), o: nat) -> (g: RecFrame)
    requires
        rides(r.now_state(), 2, (Some(id), p)),
        p.0 <= o < p.1,
    ensures
        stays(r, g),
        has_byte(g, id, o),
{
    reveal(rides);
    let s = r.now_state();
    let k = (Some(id), p);
    let q = Claim::Byte { id, at: o as int };
    if exists|x: int| 0 <= x < s.fl[2].len() && piece_in(#[trigger] s.fl[2][x], k) {
        let x = choose|x: int| 0 <= x < s.fl[2].len() && piece_in(#[trigger] s.fl[2][x], k);
        let fs = s.fl[2][x].frames;
        let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some(k);
        assert(bears(fs, q));
        assert(aloft(s, q)) by {
            reveal(aloft);
        }
    } else {
        let v = s.v;
        let (b, j) = choose|b: int, j: int|
            0 <= b < v.backlog.len() && v.backlog[b].space == 2 && v.backlog[b].next <= j < v.backlog[b].records.len()
                && piece_in(#[trigger] v.backlog[b].records[j], k);
        let fs = v.backlog[b].records[j].frames;
        let i = choose|i: int| 0 <= i < fs.len() && desc_piece(#[trigger] fs[i]) == Some(k);
        assert(bears(fs, q));
        assert(waits(v, q)) by {
            reveal(waits);
        }
    }
    lemma_stays(r, q)
}

pub(crate) proof fn lemma_cut(c: SpecConn, t: Streams, id: u64)
    requires
        c.streams.streams == Some(t),
        reset_said(id, t.marks_spec()),
    ensures
        cut_told(c, id),
{
    let (code, final_size) = choose|code: u64, final_size: u64| t.marks_spec().has(#[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
    assert(says_told(c, RecFrame::ResetStream { id, code, final_size }));
}

/// The claims of an open connection's streams are its own.
pub(crate) proof fn lemma_mark_stays(c: SpecConn, t: Streams, q: Claim) -> (g: RecFrame)
    requires
        clear(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
        t.marks_spec().has(q),
        q is Byte || q is End,
    ensures
        stays(c.ld, g),
        answers(g, q),
{
    assert(conn_out(c)(q) || conn_got(c)(q));
    assert(set_held(c.ld, conn_out(c), conn_got(c)));
    reveal(set_held);
    lemma_stays(c.ld, q)
}

/// The streams of a connection at rest that sent `f` on stream `id`, and how many bytes it counts there.
proof fn lemma_sender(c: SpecConn, id: u64, i: int) -> (t: Streams)
    requires
        clear(c),
        0 <= i < logs(c).2.len(),
        stream_of(logs(c).2[i]) == Some(id),
    ensures
        c.streams.streams == Some(t) && t.wf() && t.tx_clear() && t.ends_spec().contains_key(id),
        end_on(logs(c).2[i], id) <= t.ends_spec()[id],
{
    lemma_tied(c);
    let s = logs(c).2;
    if c.streams.streams is None {
        assert(!crate::streams::is_stream_layer_frame(s[i]));
    }
    let t = c.streams.streams->0;
    reveal(streams_tied);
    assert(end_counted(t, s[i])) by {
        assert(crate::streams::ends_counted(t, s));
    }
    reveal(end_counted);
    t
}

/// RFC 9000 §13.3: byte `o` of a stream, up to the end of a frame sent (the `i`-th), is in a packet not lost, or the stream was reset.
#[verifier::spinoff_prover]
pub proof fn lemma_byte_kept(c: SpecConn, id: u64, i: int, o: nat) -> (g: RecFrame)
    requires
        clear(c),
        c.ld.now_state().v.space_gen[2] == 0,
        0 <= i < logs(c).2.len(),
        stream_of(logs(c).2[i]) == Some(id),
        o < end_on(logs(c).2[i], id),
    ensures
        cut_told(c, id) || stays(c.ld, g) && has_byte(g, id, o),
{
    let t = lemma_sender(c, id, i);
    lemma_sent_told(t, id, o);
    if reset_said(id, t.marks_spec()) {
        lemma_cut(c, t, id);
        RecFrame::HandshakeDone
    } else if t.marks_spec().got.contains(byte(id, o)) {
        lemma_mark_stays(c, t, byte(id, o))
    } else {
        let p = choose|p: (u64, u64)| #[trigger] t.tx_flight(id).contains(p) && p.0 <= o < p.1;
        assert(rides(c.ld.now_state(), 2, (Some(id), p))) by {
            reveal(flown);
        }
        lemma_rider(c.ld, id, p, o)
    }
}

/// A frame of descriptor `g` was in a packet that the client acknowledged.
pub open spec fn got_once(c: SpecConn, g: RecFrame) -> bool {
    acked_once(c.ld, c.ld.steps.len() as int, Claim::Is(g))
}

pub open spec fn byte_got(c: SpecConn, id: u64, o: nat) -> bool {
    exists|g: RecFrame| #[trigger] got_once(c, g) && has_byte(g, id, o)
}

/// The client acknowledged the end of stream `id` and each byte of every frame sent on it.
pub open spec fn whole_got(c: SpecConn, id: u64) -> bool {
    &&& exists|g: RecFrame| #[trigger] got_once(c, g) && has_end(g, id)
    &&& forall|i: int, o: nat| 0 <= i < logs(c).2.len() && stream_of(#[trigger] logs(c).2[i]) == Some(id) && o < end_on(logs(c).2[i], id)
        ==> #[trigger] byte_got(c, id, o)
}

pub(crate) proof fn lemma_got_frame(c: SpecConn, t: Streams, q: Claim) -> (g: RecFrame)
    requires
        clear(c),
        c.streams.streams == Some(t),
        t.marks_spec().got.contains(q),
        q is Byte || q is End,
    ensures
        got_once(c, g),
        answers(g, q),
{
    let r = c.ld;
    assert(conn_got(c)(q));
    assert(acked_once(r, r.steps.len() as int, q)) by {
        assert(set_held(r, conn_out(c), conn_got(c)));
        reveal(set_held);
    }
    reveal(acked_once);
    let (t, x) = choose|t: int, x: int| 0 <= t < r.steps.len() && #[trigger] acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, q);
    lemma_bearer(r.at(t).fl[2][x].frames, q)
}

/// RFC 9000 §13.3: a RESET_STREAM sent (the `i`-th frame) is one the client was told, or the client acknowledged all of the stream.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_kept(c: SpecConn, id: u64, i: int)
    requires
        clear(c),
        0 <= i < logs(c).2.len(),
        logs(c).2[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id,
    ensures
        cut_told(c, id) || whole_got(c, id),
{
    let t = lemma_sender(c, id, i);
    lemma_tied(c);
    let s = logs(c).2;
    assert(crate::streams::ends_counted(t, s)) by {
        reveal(streams_tied);
    }
    assert(end_counted(t, s[i]));
    reveal(end_counted);
    lemma_reset_told(t, id);
    if reset_said(id, t.marks_spec()) {
        lemma_cut(c, t, id);
    } else {
        let g = lemma_got_frame(c, t, Claim::End { id });
        assert forall|n: int, o: nat| 0 <= n < s.len() && stream_of(#[trigger] s[n]) == Some(id) && o < end_on(s[n], id) implies #[trigger] byte_got(
            c,
            id,
            o,
        ) by {
            assert(end_counted(t, s[n]));
            assert(t.marks_spec().got.contains(byte(id, o)));
            let g = lemma_got_frame(c, t, byte(id, o));
        }
    }
}

/// So is the end, once all was sent.
#[verifier::spinoff_prover]
pub proof fn lemma_end_kept(c: SpecConn, id: u64, t: Streams) -> (g: RecFrame)
    requires
        clear(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
        t.ends_spec().contains_key(id),
        t.tx_part(id) is Some ==> t.send_reset(id) || t.fin_sent(id) && t.ends_spec()[id] >= t.wrote(id).len(),
    ensures
        cut_told(c, id) || stays(c.ld, g) && has_end(g, id),
{
    lemma_tied(c);
    lemma_end_told(t, id);
    if reset_said(id, t.marks_spec()) {
        lemma_cut(c, t, id);
        RecFrame::HandshakeDone
    } else {
        lemma_mark_stays(c, t, Claim::End { id })
    }
}

/// The end of a response that h3 gave whole and of which all was sent (the `i`-th frame ends where it does), where nothing that waits in the
/// glue's queue could go on: it is in a packet not lost, or the stream was reset.
#[verifier::spinoff_prover]
pub proof fn lemma_last_kept(v: SpecH3Server, id: u64, i: int) -> (g: RecFrame)
    requires
        clear(v.conn),
        v.conn.ld.now_state().v.space_gen[2] == 0,
        v.conn.v_phase_spec() is Open,
        h3s_bytes_ok(v),
        !h3s_flush_due(v),
        id % 4 == 0,
        !v.parts.contains(id),
        0 < v.v_emitted(id).len() <= VARINT_MAX,
        0 <= i < logs(v.conn).2.len(),
        stream_of(logs(v.conn).2[i]) == Some(id),
        end_on(logs(v.conn).2[i], id) == v.v_emitted(id).len(),
    ensures
        cut_told(v.conn, id) || stays(v.conn.ld, g) && has_end(g, id),
{
    let c = v.conn;
    let t = lemma_sender(c, id, i);
    let m = v.v_emitted(id);
    if t.tx_part(id) is Some && !t.send_reset(id) {
        lemma_ends_wrote(t, id);
        reveal(h3s_bytes_ok);
        assert(h3s_bytes_on(v, id));
        assert(tx_match(t, v.pending, m, id) && tx_done(t, v.pending, v.em(), id));
        if fin_waits(v.pending, id) {
            let k = choose|k: int| 0 <= k < v.pending.len() && (#[trigger] v.pending[k]).id == id && v.pending[k].fin && v.pending[k].off
                <= v.pending[k].data.len();
            let e = v.pending[k];
            assert(tx_entry(t, m, e));
            assert(e.data.skip(e.off as int).len() == 0);
            assert(entry_goes(c, e));
            reveal(h3s_flush_due);
        }
    }
    lemma_end_kept(c, id, t)
}

} // verus!
