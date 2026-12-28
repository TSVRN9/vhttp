//! A. HTTP: what each stream we send on holds (`answered`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_own::rfc_own_status;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::{rfc_h3_abort, rfc_h3_close, RfcH3Trace};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames, nonincreasing};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_seen;
#[cfg(verus_keep_ghost)]
use h3::conn::events_fs;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::{fields_size, fits_peer, resp_fields, response_wire};
#[cfg(verus_keep_ghost)]
use h3::uni::{kind_of_bytes, rfc_uni_stream};
#[allow(unused_imports)]
use h3::uni::UniKind;
#[allow(unused_imports)]
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
use h3::request::{rfc_request_stream, ReqError};
#[allow(unused_imports)]
use quic::codes::*;
use quic::frame::SpecFrame;

verus! {

/// The bytes of stream `id` HTTP/3 has read, and whether to its end.
pub open spec fn h3_read(a: Seq<Act>, id: u64) -> (nat, bool)
    decreases a.len(),
{
    if a.len() == 0 {
        (0, false)
    } else {
        match a.last() {
            Act::Read { id: i, n, fin } if i == id => (n, fin),
            _ => h3_read(a.drop_last(), id),
        }
    }
}

/// The streams HTTP/3 has read.
pub open spec fn read_ids(a: Seq<Act>) -> Set<u64>
    decreases a.len(),
{
    if a.len() == 0 {
        Set::empty()
    } else {
        match a.last() {
            Act::Read { id, .. } => read_ids(a.drop_last()).insert(id),
            _ => read_ids(a.drop_last()),
        }
    }
}

pub open spec fn read_bytes(h: Seq<Ev>, a: Seq<Act>, id: u64) -> Seq<u8> {
    bytes_in(frames_in(h, a), id).take(h3_read(a, id).0 as int)
}

pub open spec fn read_ok(h: Seq<Ev>, a: Seq<Act>, id: u64, n: nat, fin: bool) -> bool {
    &&& h3_read(a, id).0 <= n <= bytes_in(frames_in(h, a), id).len() && !h3_read(a, id).1
    &&& fin ==> ended_at(frames_in(h, a), id, n)
    &&& fin || h3_read(a, id).0 < n
}

/// The response the bytes read on request stream `id` are owed (`theorem::reply_to`): 501 for the CONNECT this server does
/// not implement (RFC 9110 §9.1), 421 for a scheme it does not serve or an authority its certificate does not name
/// (§15.5.20), 431 for a header section larger than it takes (RFC 6585 §5), else the handler's (`static_response`).
pub open spec fn owed_reply(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, id: u64) -> Option<SpecResponse> {
    if id % 4 == 0 {
        reply_to(cfg, read_bytes(h, a, id))
    } else {
        None
    }
}

/// Stream `id` holds the response its request is owed after the acts `a`, whole.
pub open spec fn holds_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    l.out.contains_key(id) && (owed_reply(h, cfg, a, id) matches Some(r) && response_wire(l.out[id], r))
}

/// The response to the request on stream `id` was written.
pub open spec fn was_replied(a: Seq<Act>, id: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id })
}

/// A: what stream `id` may hold. A request stream holds the one response its request has; stream 3 is our control stream; we
/// open no other.
pub open spec fn answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    l.out.contains_key(id) && if id % 4 == 0 {
        was_replied(a, id) && (owed_reply(h, cfg, a, id) matches Some(r) && response_wire(l.out[id], r))
    } else {
        id == 3 && exists|gs: Seq<u64>| #[trigger] nonincreasing(gs) && l.out[3] == ctrl_preamble() + goaway_frames(gs)
    }
}

/// Frame `f`, if a STREAM frame, is a piece of what its stream may hold, and ends only a request's, where the response does.
pub open spec fn stream_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: SpecFrame) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, fin } ==> {
        &&& answered(h, cfg, l, a, stream_id)
        &&& is_piece(data, l.out[stream_id], offset)
        &&& fin ==> stream_id % 4 == 0 && offset + data.len() == l.out[stream_id].len()
    }
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# The GOAWAY
//# frame contains an identifier that indicates to the receiver the range
//# of requests or pushes that were or might be processed in this
//# connection.
//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# This
//# identifier MAY be zero if no requests or pushes were processed.
/// Every GOAWAY names a request stream past the ones answered and past the ones read before the server was asked to stop: 0 when there
/// was none of either, and only then. The identifiers are varints (`varints`): `spec_varint` writes a number past `VARINT_MAX` as it does 0,
/// so without the bound a GOAWAY of 0 would be read as one of a number that no GOAWAY can carry.
pub open spec fn goaways_ok(h: Seq<Ev>, l: Life) -> bool {
    l.out.contains_key(3) ==> forall|gs: Seq<u64>, i: int, id: u64| #![trigger goaway_frames(gs), gs[i], l.out.contains_key(id)]
        l.out[3] == ctrl_preamble() + goaway_frames(gs) && varints(gs) && 0 <= i < gs.len() ==> gs[i] % 4 == 0 && (id % 4 == 0
            && (l.out.contains_key(id) || read_before_stop(h, l.acts, id)) ==> id < gs[i])
}

/// Each of `gs` is a number a varint holds (RFC 9000 §16).
pub open spec fn varints(gs: Seq<u64>) -> bool {
    forall|i: int| 0 <= i < gs.len() ==> #[trigger] gs[i] <= h3::frame::VARINT_MAX
}

/// HTTP/3 had read request stream `id` at a clock read before which nobody had asked the server to stop.
pub open spec fn read_before_stop(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    exists|n: int| 0 <= n <= a.len() && (last_tick(#[trigger] a.take(n)) matches Some(t) && !stopped(h, t)) && h3_read(a.take(n), id).0 > 0
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An implementation that
//# has received this parameter SHOULD NOT send an HTTP message header
//# that exceeds the indicated size, as the peer will likely refuse to
//# process it.
/// The client's SETTINGS, as HTTP/3 has read them, allow no header section as large as the response to request `id` has. The
/// request is then cancelled (`frame_ok`, `owes_reset`).
pub open spec fn over_their_limit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    let t = h3_seen(h, l, a);
    owed_reply(h, cfg, a, id) matches Some(r) && exists|y: u64| #[trigger] t.uni.contains_key(y) && kind_of_bytes(t.uni[y]) is Control
        && !fits_peer(events_fs(rfc_uni_stream(t.uni[y], false, rfc_seen(t, y)).0, None), fields_size(resp_fields(r)))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//# Malformed requests or responses that are
//# detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
/// The bytes read of request `id` end in a stream error, behind a head that is whole or not: the stream is reset (`owes_reset`).
#[verifier::opaque]
pub open spec fn stream_error(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).1 matches Some(ReqError::Stream(_))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server can send a complete
//# response prior to the client sending an entire request if the response
//# does not depend on any portion of the request that has not been sent
//# and received.
/// The bytes read of request `id` hold no stream error, or their head is one HTTP/3 answers itself (CONNECT, a scheme that is not http's: `rfc_own_status`).
/// That answer depends on the head alone, and the bytes behind it are dropped unread. Any other response is the application's, which is given no request
/// whose stream is in error.
#[verifier::opaque]
pub open spec fn unspoilt(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    !stream_error(h, a, id) || rfc_own_status(read_bytes(h, a, id)) is Some
}

/// The bytes read of request `id` ended in a stream error at an earlier clock read.
#[verifier::opaque]
pub open spec fn error_known(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    exists|n: int| 0 <= n < a.len() && #[trigger] a[n] is Tick && stream_error(h, a.take(n), id)
}

/// Request `id` may be given a response: no stream error was seen at an earlier clock read, and what is read now allows it (`unspoilt`).
pub open spec fn may_reply(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    !error_known(h, a, id) && unspoilt(h, a, id)
}

/// A GOAWAY we sent says that request `id`, or a later one HTTP/3 has read of, is not processed (RFC 9114 §5.2).
pub open spec fn turned_away(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    let gs = h3_seen(h, l, a).goaways;
    gs.len() > 0 && id >= gs.last()
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# When the server cancels a request without performing any application
//# processing, the request is considered "rejected".  The server SHOULD
//# abort its response stream with the error code H3_REQUEST_REJECTED.
/// The operator asked us to stop, and a GOAWAY we wrote, sent or not, says that request `id` is not processed. (`goaways_ok` has none for a request
/// that was answered, or read before the stop.) Its stream is reset (`owes_reset`), and that may go out before the GOAWAY, or with it.
#[verifier::opaque]
pub open spec fn turns_away(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    (last_tick(a) matches Some(t) && stopped(h, t)) && kept_out_by(l, id)
}

/// Our SETTINGS and then GOAWAYs of the identifiers `gs` are in the first `n` bytes of `out`, what our control stream carries. (Varints, as in `goaways_ok`: the bytes of a
/// number no GOAWAY can carry are those of 0.)
pub open spec fn goaways_by(out: Seq<u8>, n: nat, gs: Seq<u64>) -> bool {
    varints(gs) && (ctrl_preamble() + goaway_frames(gs)).is_prefix_of(out) && (ctrl_preamble() + goaway_frames(gs)).len() <= n
}

/// Every GOAWAY identifier in the first `n` of them: none before our SETTINGS went whole.
pub open spec fn goaways_in(out: Seq<u8>, n: nat) -> Seq<u64> {
    if goaways_by(out, n, Seq::empty()) {
        choose|gs: Seq<u64>| #[trigger] goaways_by(out, n, gs) && forall|g2: Seq<u64>| #[trigger] goaways_by(out, n, g2) ==> goaway_frames(g2).len()
            <= goaway_frames(gs).len()
    } else {
        Seq::empty()
    }
}

/// What HTTP/3 has read, for the RFC 9114 and 9204 errors (`rfc_h3_close`, `rfc_h3_abort`).
pub open spec fn h3_seen(h: Seq<Ev>, l: Life, a: Seq<Act>) -> RfcH3Trace {
    RfcH3Trace {
        req: Map::new(read_ids(a).filter(|id: u64| id % 4 == 0), |id: u64| read_bytes(h, a, id)),
        uni: Map::new(read_ids(a).filter(|id: u64| id % 4 == 2), |id: u64| read_bytes(h, a, id)),
        goaways: if l.out.contains_key(3) { goaways_in(l.out[3], high(frames_out(h, a), 3)) } else { Seq::empty() },
    }
}

} // verus!
