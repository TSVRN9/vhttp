//! A. HTTP: what each stream we send on holds (`answered`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::handler::spec_answer;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::{rfc_h3_abort, rfc_h3_close, RfcH3Trace};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames, nonincreasing};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::{empty_response, response_wire};
#[allow(unused_imports)]
use h3::message::{SpecRequestHead, SpecResponse};
#[cfg(verus_keep_ghost)]
use h3::message::http_scheme;
#[cfg(verus_keep_ghost)]
use h3::request::rfc_request_stream;
#[allow(unused_imports)]
use h3::request::SpecReqEvent;
#[allow(unused_imports)]
use quic::codes::*;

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

/// The response to a request: 501 for the CONNECT this server does not implement (RFC 9110 §9.1), 421 for a scheme it
/// does not serve or an authority its certificate does not name (§15.5.20), else the handler's (`static_response`).
pub open spec fn reply(cfg: SpecConfig, q: SpecRequestHead) -> SpecResponse {
    match q {
        SpecRequestHead::Connect { .. } => empty_response(501),
        SpecRequestHead::Request(r) => if http_scheme(r.scheme) {
            spec_answer(cert_names(cfg), r)
        } else {
            empty_response(421)
        },
    }
}

/// The request the bytes read on stream `id` begin with (RFC 9114 §4.1, §7; RFC 9204).
pub open spec fn head_on(h: Seq<Ev>, a: Seq<Act>, id: u64) -> Option<SpecRequestHead> {
    let evs = rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).0;
    if id % 4 == 0 && evs.len() > 0 {
        match evs[0] {
            SpecReqEvent::Head(q) => Some(q),
            _ => None,
        }
    } else {
        None
    }
}

/// A: what stream `id` may hold. A request stream holds the one response its request has; stream 3 is our control stream; we
/// open no other.
pub open spec fn answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    l.out.contains_key(id) && if id % 4 == 0 {
        head_on(h, a, id) matches Some(q) && response_wire(l.out[id], reply(cfg, q))
    } else {
        id == 3 && exists|gs: Seq<u64>| #[trigger] nonincreasing(gs) && l.out[3] == ctrl_preamble() + goaway_frames(gs)
    }
}

/// The GOAWAY identifiers our control stream has carried up to `n` bytes.
pub open spec fn goaways_in(l: Life, n: nat) -> Seq<u64> {
    choose|gs: Seq<u64>| (ctrl_preamble() + goaway_frames(gs)).is_prefix_of(l.out[3]) && (ctrl_preamble() + goaway_frames(gs)).len() <= n
        && forall|g2: Seq<u64>| (#[trigger] goaway_frames(g2)).len() > goaway_frames(gs).len() && (ctrl_preamble()
            + goaway_frames(g2)).is_prefix_of(l.out[3]) ==> (ctrl_preamble() + goaway_frames(g2)).len() > n
}

/// What HTTP/3 has read, for the RFC 9114 and 9204 errors (`rfc_h3_close`, `rfc_h3_abort`).
pub open spec fn h3_seen(h: Seq<Ev>, l: Life, a: Seq<Act>) -> RfcH3Trace {
    RfcH3Trace {
        req: Map::new(read_ids(a).filter(|id: u64| id % 4 == 0), |id: u64| read_bytes(h, a, id)),
        uni: Map::new(read_ids(a).filter(|id: u64| id % 4 == 2), |id: u64| read_bytes(h, a, id)),
        goaways: if l.out.contains_key(3) { goaways_in(l, high(frames_out(h, a), 3)) } else { Seq::empty() },
    }
}

} // verus!
