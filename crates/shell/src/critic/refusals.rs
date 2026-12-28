//! Where `Duty::Read` and `Duty::Reply` refused a lawful server (docs/rca/2026-12-25-reply-while-held-back.md): for each, the history, no debt any more, and the
//! breach next to it, a debt still.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::critic::debt::*;
use crate::critic::get::http::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_own::rfc_own_status;
use h3::api_spec::h3_refused::rfc_h3_abort;
use h3::conn::spec_requests::no_internal;
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
use h3::request::{rfc_request_stream, ReqError};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
//# Generating these errors is not mandatory, because
//# requiring that an endpoint generate these errors also means that the
//# endpoint needs to maintain the final size state for closed streams,
//# which could mean a significant state commitment.
/// MM-151 (fixed), which was too strict: a client sent bytes past the end that HTTP/3 had read, and they were owed a reading at every wait from then
/// on.
pub proof fn lemma_read_past_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: nat)
    requires
        h3_read(a, id).1,
    ensures
        !owing(h, cfg, l, a, until, Duty::Read(id, n)),
{
    reveal(owing);
}

/// The breach: a byte came, the end was not read, and the server sleeps on it.
pub proof fn lemma_unread_byte_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: nat)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        id % 2 == 0 && !reset_by(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        !h3_read(a, id).1 && h3_read(a, id).0 <= n < bytes_in(frames_in(h, a), id).len(),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_read_debt(h, cfg, l, a, until, id, n);
    lemma_debt(h, cfg, l, a, until, Duty::Read(id, n));
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
/// MM-160 (fixed), which was too strict: a request whose head is whole and whose bytes then end in a stream error was owed its response until the
/// RESET_STREAM went out, and the congestion window may hold that back.
pub proof fn lemma_reset_held_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).1 matches Some(ReqError::Stream(_)),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    assert(stream_error(h, a, id)) by { reveal(stream_error); }
    lemma_error_no_reply(h, cfg, l, a, until, id);
}

proof fn lemma_error_no_reply(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        stream_error(h, a, id),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    reveal(owing);
}

/// There is such a request, which the old clause held to its response: a GET whose HEADERS frame comes twice.
#[verifier::spinoff_prover]
pub proof fn lemma_malformed_get_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        id % 4 == 0 && !h3_read(a, id).1,
        read_bytes(h, a, id) == get_bytes() + get_bytes(),
    ensures
        owed_reply(h, cfg, a, id) is Some,
        stream_error(h, a, id),
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    hide(rfc_request_stream);
    hide(reply_to);
    hide(get_bytes);
    hide(get_request);
    hide(read_bytes);
    lemma_get_twice_reply(cfg);
    lemma_get_twice();
    reveal(stream_error);
    lemma_error_no_reply(h, cfg, l, a, until, id);
}

#[verifier::spinoff_prover]
proof fn lemma_get_twice_reply(cfg: SpecConfig)
    ensures
        reply_to(cfg, get_bytes() + get_bytes()) is Some,
{
    hide(rfc_request_stream);
    hide(get_bytes);
    hide(get_request);
    hide(reply);
    lemma_get_twice();
}

/// The breach: that request's stream is neither ended nor reset, a datagram may go, and the server sleeps.
pub proof fn lemma_error_unreset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        id % 4 == 0 && stream_error(h, a, id),
        // MM-reset-late: no response was written before the error was known
        !replied_first(h, a, id),
        !all_through(h, a, id) && !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(owes_reset(h, cfg, l, a, id)) by { reveal(stream_error); }
    lemma_reset_owed(h, cfg, l, a, id, until);
    lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Requests or pushes with the indicated identifier or greater are
//# rejected (Section 4.1.1) by the sender of the GOAWAY.
/// MM-161 (fixed), which was too strict: a GOAWAY was written and waits to be sent, for the congestion window or the client's credit. HTTP/3 turned
/// request `id` away under it, and the response was owed until the GOAWAY went out.
pub proof fn lemma_goaway_waits_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        last_tick(a) matches Some(t) && stopped(h, t),
        kept_out_by(l, id),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    assert(turns_away(h, l, a, id)) by { reveal(turns_away); }
    lemma_away_no_reply(h, cfg, l, a, until, id);
}

proof fn lemma_away_no_reply(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        turns_away(h, l, a, id),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    reveal(owing);
}

/// There is such a GOAWAY: of 0, on the control stream behind its SETTINGS.
pub proof fn lemma_zero_goaway_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        last_tick(a) matches Some(t) && stopped(h, t),
        l.out.contains_key(3) && l.out[3] == ctrl_preamble() + goaway_frames(seq![0u64]),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    let gs = seq![0u64];
    assert(l.out[3] == ctrl_preamble() + goaway_frames(gs) && varints(gs) && gs[0] <= id);
    lemma_goaway_waits_rejects(h, cfg, l, a, until, id);
}

/// The breach: such a request was read, its stream is neither ended nor reset, a datagram may go, and the server sleeps.
pub proof fn lemma_turned_away_unreset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        id % 4 == 0 && turns_away(h, l, a, id) && h3_read(a, id).0 > 0,
        !all_through(h, a, id) && !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
        !clogged(h, l, a) && !all_busy(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_reset_owed(h, cfg, l, a, id, until);
    lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

/// Nor does a GOAWAY excuse a server that nobody asked to stop.
pub proof fn lemma_unasked_goaway_rejects(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64)
    requires
        last_tick(a) matches Some(t) ==> !stopped(h, t),
    ensures
        !turns_away(h, l, a, id) && !goaway_held(h, l, a),
{
    reveal(turns_away);
    reveal(goaway_held);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# When the server cancels a request without performing any application
//# processing, the request is considered "rejected".  The server SHOULD
//# abort its response stream with the error code H3_REQUEST_REJECTED.
/// MM-162 (fixed), which was too strict: the STOP_SENDING and the RESET_STREAM of a request turned away went out before the GOAWAY, or in one datagram
/// with it, and had no ground (`frame_ok` judges a datagram by what was sent before it).
pub proof fn lemma_rejected_ahead_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64)
    requires
        k is OneRtt,
        turns_away(h, l, a, stream_id),
        stream_id % 4 == 0 && h3_read(a, stream_id).0 > 0,
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::StopSending { stream_id, error_code: h3::codes::H3_REQUEST_REJECTED }),
{
}

/// So may its RESET_STREAM, once HTTP/3 has read of it, be it an end alone.
pub proof fn lemma_reset_ahead_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64)
    requires
        k is OneRtt,
        turns_away(h, l, a, stream_id),
        stream_id % 4 == 0 && read_ids(a).contains(stream_id),
        !all_through(h, a, stream_id) && !reset_by(s, stream_id),
        high(s, stream_id) <= u64::MAX,
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id, error_code: h3::codes::H3_REQUEST_REJECTED, final_size: high(s, stream_id) as u64 }),
{
}

/// The breach: a stream that HTTP/3 has read nothing of, which the client may never have opened, is reset, and a GOAWAY is no ground for it.
pub proof fn lemma_unread_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, error_code: u64, final_size: u64)
    requires
        !read_ids(a).contains(stream_id),
        times_in(frames_in(h, a), SpecFrame::StopSending { stream_id, error_code }) == 0,
        !reset_by(frames_in(h, a), stream_id),
        !over_their_limit(h, cfg, l, a, stream_id),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id, error_code, final_size }),
{
}

/// MM-163 (fixed), which was too strict: ten responses were sent and are not acknowledged, which is all the memory there is for what we send. The
/// GOAWAY waits for some, and HTTP/3 answers no request while output of its own waits; the clause knew the bytes of a response alone.
pub proof fn lemma_goaway_for_memory_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        goaway_held(h, l, a),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    reveal(owing);
}

pub proof fn lemma_send_buffers()
    ensures
        send_buffers() == 10,
{
    assert(send_buffers() == 10) by (compute);
}

/// The breach: fewer responses than that are out, so there is memory for the GOAWAY, and it excuses nothing.
pub proof fn lemma_goaway_has_room_rejects(h: Seq<Ev>, l: Life, a: Seq<Act>, s: Set<u64>)
    requires
        s.finite() && s.len() < 10,
        forall|id: u64| #[trigger] bytes_kept(h, a, id) ==> s.contains(id),
    ensures
        !goaway_held(h, l, a),
{
    reveal(goaway_held);
    lemma_send_buffers();
    if goaway_held(h, l, a) {
        let ids = choose|ids: Seq<u64>| #[trigger] ids.no_duplicates() && ids.len() >= send_buffers() && forall|i: int| 0 <= i < ids.len() ==> bytes_kept(h, a, #[trigger] ids[i]);
        ids.unique_seq_to_set();
        assert forall|x: u64| ids.to_set().contains(x) implies s.contains(x) by {
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
            assert(bytes_kept(h, a, ids[i]));
        }
        vstd::set_lib::lemma_len_subset(ids.to_set(), s);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# When the server does
//# not need to receive the remainder of the request, it MAY abort
//# reading the request stream, send a complete response, and cleanly
//# close the sending part of the stream.
/// A request that is the application's to answer, which RFC 9114 lets us abort with any code at all, is owed
/// no response. (The one ground of `quic::h3s_why::stop_why` beside `rfc_h3_abort`, a response the client's SETTINGS do not allow, is
/// `over_their_limit`, an exception too: `debt::lemma_owed_whatever_rejects`.)
pub proof fn lemma_aborted_is_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, c: u64)
    requires
        read_ids(a).contains(id),
        rfc_h3_abort(h3_seen(h, l, a), id, h3_read(a, id).1, c),
        no_internal(rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).0),
        rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).1 != Some(ReqError::HeadTooLarge),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    hide(rfc_request_stream);
    lemma_seen_bytes(h, l, a, id);
    if turned_away(h, l, a, id) {
        lemma_sent_away_no_reply(h, cfg, l, a, until, id);
    } else {
        lemma_reset_held_back_rejects(h, cfg, l, a, until, id);
    }
}

proof fn lemma_seen_bytes(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64)
    requires
        read_ids(a).contains(id) && id % 4 == 0,
    ensures
        h3_seen(h, l, a).req[id] == read_bytes(h, a, id),
{
}

proof fn lemma_sent_away_no_reply(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        turned_away(h, l, a, id),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    reveal(owing);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
/// MM-193 (fixed): a request that HTTP/3 had read as malformed before the clock read `a[n]` gets the response of a good one after it. With that response's end sent,
/// no duty asks for the reset any more (`owes_reset`).
pub proof fn lemma_malformed_answered_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: int)
    requires
        0 <= n < a.len() && a[n] is Tick,
        stream_error(h, a.take(n), id),
    ensures
        !act_ok(h, cfg, l, a, Act::Reply { id }),
{
    reveal(error_known);
}

/// There is such a request, and the old clause took its response: a GET whose HEADERS frame comes twice.
pub proof fn lemma_malformed_get_answered_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: int)
    requires
        0 <= n < a.len() && a[n] is Tick && a.len() > 0,
        id % 4 == 0 && !h3_read(a.take(n), id).1,
        read_bytes(h, a.take(n), id) == get_bytes() + get_bytes(),
        read_bytes(h, a, id) == get_bytes() + get_bytes(),
    ensures
        owed_reply(h, cfg, a, id) is Some,
        !act_ok(h, cfg, l, a, Act::Reply { id }),
{
    hide(act_ok);
    lemma_malformed_get_rejects(h, cfg, l, a.take(n), None, id);
    lemma_malformed_answered_rejects(h, cfg, l, a, id, n);
    lemma_get_twice_reply(cfg);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
/// mm-reply-same-turn (fixed), which was laxer: the reads of the turn had already shown the error and no clock read had passed (`error_known`), so the
/// response of a good request was let, and no RESET_STREAM was owed after it.
pub proof fn lemma_reply_in_the_turn_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        stream_error(h, a, id),
        rfc_own_status(read_bytes(h, a, id)) is None,
    ensures
        !act_ok(h, cfg, l, a, Act::Reply { id }),
{
}

/// HTTP/3 does not answer that GET itself.
#[verifier::spinoff_prover]
proof fn lemma_get_twice_not_own()
    ensures
        rfc_own_status(get_bytes() + get_bytes()) is None,
{
    hide(rfc_request_stream);
    hide(get_bytes);
    lemma_get_twice();
    reveal(rfc_own_status);
    reveal(get_request);
}

/// There is such a request: a GET whose HEADERS frame comes twice, read in this turn.
#[verifier::spinoff_prover]
pub proof fn lemma_malformed_get_in_the_turn_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        id % 4 == 0 && !h3_read(a, id).1,
        read_bytes(h, a, id) == get_bytes() + get_bytes(),
    ensures
        owed_reply(h, cfg, a, id) is Some,
        !act_ok(h, cfg, l, a, Act::Reply { id }),
{
    hide(act_ok);
    lemma_malformed_get_rejects(h, cfg, l, a, None, id);
    lemma_get_twice_not_own();
    lemma_reply_in_the_turn_rejects(h, cfg, l, a, id);
}

/// The clause nearest to it is too strict: HTTP/3 answers some heads itself (`rfc_own_status`) and drops the bytes behind them unread, so an error
/// there does not take that answer away. A response before any stream error is read stays let.
pub proof fn lemma_own_answer_let(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        !error_known(h, a, id),
        rfc_own_status(read_bytes(h, a, id)) is Some || !stream_error(h, a, id),
    ensures
        may_reply(h, a, id),
{
}

} // verus!
