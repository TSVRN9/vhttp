//! Where `Duty::Read` and `Duty::Reply` refused a lawful server (docs/areas/cl-refusals.md): for each, the history, no debt any more, and the
//! breach next to it, a debt still.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::critic::debt::*;
use crate::critic::get::http::*;
use crate::master::*;
use crate::theorem::*;
use h3::request::{rfc_request_stream, ReqError};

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
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        id % 2 == 0 && !reset_by(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        !h3_read(a, id).1 && h3_read(a, id).0 <= n < bytes_in(frames_in(h, a), id).len(),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(owing(h, cfg, l, a, until, Duty::Read(id, n))) by { reveal(owing); }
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
pub proof fn lemma_get_twice_owed(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, id: u64)
    requires
        id % 4 == 0 && !h3_read(a, id).1,
        read_bytes(h, a, id) == get_bytes() + get_bytes(),
    ensures
        owed_reply(h, cfg, a, id) is Some,
        stream_error(h, a, id),
{
    hide(rfc_request_stream);
    hide(reply_to);
    hide(get_bytes);
    hide(get_request);
    hide(read_bytes);
    lemma_get_twice_reply(cfg);
    lemma_get_twice();
    reveal(stream_error);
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
        !all_through(h, a, id) && !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)),
        !carried_by(h, a, |x: Fr| x.f matches quic::frame::SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(owes_reset(h, cfg, l, a, id)) by { reveal(stream_error); }
    lemma_reset_owed(h, cfg, l, a, id, until);
    lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

} // verus!
