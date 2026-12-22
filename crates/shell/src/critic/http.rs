//! Findings where HTTP/3 meets the statement (docs/areas, mastercheck): what a body call, a response and h3's pump may
//! do to the requests held and the answers queued.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use loader::load::names::covers;
#[cfg(verus_keep_ghost)]
use super::conns::{open_slot, swapped};
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::message::{SpecRequest, SpecResponse};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::{h3s_step_pump, h3s_step_send_body};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_held_at, h3s_held_ok, SendError};
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_next_req;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{respond_step, send_body_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// `q` with every request forgotten and h3 closed.
pub open spec fn hushed(q: SpecQuicServer) -> SpecQuicServer {
    super::conns::with_h3(q, SpecH3 { closed: true, ..q.h3s.h3 }, Map::empty())
}

/// MC-27: a body call that is not `Busy` may close h3 and forget every request held, those of the other streams too,
/// whether it wrote the piece or refused it: `h3s_step_send_body` frames neither `h3` nor `held`.
pub proof fn lemma_body_forgets_requests(
    a: SpecQuicServer,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    b: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<usize, SendError>,
)
    requires
        send_body_step(a, id, data, fin, b, ev, r),
        r != Err::<usize, SendError>(SendError::Busy),
    ensures
        send_body_step(a, id, data, fin, hushed(b), ev, r),
{
    reveal(send_body_step);
    reveal(h3s_step_send_body);
    reveal(h3s_held_at);
    let h = hushed(b).h3s;
    assert forall|j: u64| #[trigger] h.v_emitted(j) == b.h3s.v_emitted(j) by {}
    assert(h3s_step_send_body(a.h3s, h, id, data, fin, Seq::empty(), ev, r));
}

/// MC-28: h3's pump may throw away every response queued, or put any other bytes in the queue: `h3s_ensures_pump` says
/// nothing of `pending`, `emitted`, `written`, `dropped` or `held`.
pub proof fn lemma_pump_swaps_queue(
    old: SpecH3Server,
    new: SpecH3Server,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
    pending: Seq<SpecPending>,
    held: Map<u64, SpecRequest>,
)
    requires
        h3s_step_pump(old, new, a0, a1),
    ensures
        h3s_step_pump(old, SpecH3Server { pending, held, ..new }, a0, a1),
{
    reveal(h3s_step_pump);
}

/// MC-10: any response the connection can send answers the next request, whatever that request asked, unless its authority is
/// not one the certificate names (`authority_judged`: 421): else the statement names neither the handler nor the request.
pub proof fn lemma_any_response_answers(
    s: SpecServer,
    c: ConnId,
    id: u64,
    resp: SpecResponse,
    fin: bool,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<(), SendError>,
)
    requires
        open_slot(s, c),
        respond_step(s.slots[c].q, id, resp, fin, q, ev, r),
        h3s_next_req(s.slots[c].q.h3s, id),
        r != Err::<(), SendError>(SendError::Busy),
        s.slots[c].q.h3s.held.contains_key(id),
        covers(cert_names(s.cfg), s.slots[c].q.h3s.held[id].authority),
    ensures
        unit_ok(s, Unit::Slot { c }, swapped(s, c, q)),
{
    let t = swapped(s, c, q);
    assert(t.slots.dom() =~= s.slots.dom());
    assert(shell_answered(s.slots[c].q, t.slots[c].q));
    assert(shell_sent(s.slots[c].q, t.slots[c].q));
    assert(units_frame(s, t, Some(c)));
    assert(authority_judged(cert_names(s.cfg), s.slots[c].q, t.slots[c].q));
}

} // verus!
