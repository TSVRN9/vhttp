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
use crate::h3s_credit::*;
use crate::recovery::riding::{piece_in, rides};
use crate::recovery::spaces::desc_piece;
use crate::rfc_close::streams_tied;
use crate::rfc_conn::q_tied;
use crate::sent::RecFrame;
use crate::streams::{byte, end_counted, lemma_end_told, lemma_sent_told, reset_said, Streams};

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
    exists|code: u64, final_size: u64| #[trigger] told(c, RecFrame::ResetStream { id, code, final_size })
}

spec fn answers(g: RecFrame, q: Claim) -> bool {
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
proof fn lemma_rider(r: LdRun, id: u64, p: (u64, u64), o: nat) -> (g: RecFrame)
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

proof fn lemma_cut(c: SpecConn, t: Streams, id: u64)
    requires
        c.streams.streams == Some(t),
        reset_said(id, t.marks_spec()),
    ensures
        cut_told(c, id),
{
    let (code, final_size) = choose|code: u64, final_size: u64| t.marks_spec().has(#[trigger] crate::streams::is(RecFrame::ResetStream { id, code, final_size }));
    assert(told(c, RecFrame::ResetStream { id, code, final_size }));
}

/// The claims of an open connection's streams are its own.
proof fn lemma_mark_stays(c: SpecConn, t: Streams, q: Claim) -> (g: RecFrame)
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
        id % 4 == 0 || c.streams.streams->0.tx_part(id) is Some,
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

/// So is the end, once all was sent.
#[verifier::spinoff_prover]
pub proof fn lemma_end_kept(c: SpecConn, id: u64, t: Streams) -> (g: RecFrame)
    requires
        clear(c),
        c.ld.now_state().v.space_gen[2] == 0,
        c.streams.streams == Some(t),
        t.ends_spec().contains_key(id),
        id % 4 == 0 || t.tx_part(id) is Some,
        !t.is_removed(id) ==> t.fin_sent(id) && t.ends_spec()[id] == t.wrote(id).len(),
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

} // verus!
