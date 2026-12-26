//! Findings where HTTP/3 meets the statement (docs/areas, mastercheck): what a body call, a response and h3's pump may
//! do to the requests held and the answers queued.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::response_wire;
#[cfg(verus_keep_ghost)]
use h3::message::SpecRequest;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::{h3s_step_pump, h3s_step_send_body};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_view::{SpecH3Server, SpecPending};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_closes::h3s_pump_closes;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_ensures::h3s_pump_emits;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::send_body_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// MC-27 (fixed): a body call forgets a request held, or closes h3.
pub proof fn lemma_body_forgets_requests_rejects(
    a: SpecQuicServer,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    b: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<usize, SendError>,
)
    requires
        b.h3s.held != a.h3s.held || b.h3s.h3.v_closed() != a.h3s.h3.v_closed(),
    ensures
        !send_body_step(a, id, data, fin, b, ev, r),
{
    reveal(send_body_step);
    reveal(h3s_step_send_body);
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
    let n2 = SpecH3Server { pending, held, ..new };
    reveal(h3s_step_pump);
    assert(h3s_pump_emits(old, n2)) by {
        reveal(h3s_pump_emits);
        assert(n2.v_conn_spec() == new.v_conn_spec() && n2.v_started_spec() == new.v_started_spec() && n2.v_h3_spec() == new.v_h3_spec());
        assert forall|j: u64| new.v_emitted(j) == old.v_emitted(j) implies #[trigger] n2.v_emitted(j) == old.v_emitted(j) by {}
    }
    assert(h3s_pump_closes(old, n2)) by { reveal(h3s_pump_closes); }
    assert(quic::h3s_once::h3s_once(old, n2)) by {
        quic::h3s_once::lemma_once_same(new, n2);
        quic::h3s_once::lemma_once_trans(old, new, n2);
    }
}

/// MC-10 (closed by phase-cl-httpgapsh): a request stream was sent something that is not, whole, the response the bytes heard
/// there are owed (`reply_to`: the handler's, 421, 431 or 501).
pub proof fn lemma_any_response_rejects(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, id: u64)
    requires
        0 <= i < run.len(),
        run[i].slots.contains_key(c),
        id % 4 == 0,
        run[i].slots[c].q.h3s.v_emitted(id).len() > 0,
        !(reply_to(run[i].cfg, run[i].slots[c].q.h3s.v_heard(id)) matches Some(r) && response_wire(run[i].slots[c].q.h3s.v_emitted(id), r)),
    ensures
        !server_ok_run(h, cfg, run, units),
{
    let v = run[i].slots[c].q.h3s;
    if server_ok_run(h, cfg, run, units) {
        reveal(answers_ok);
        reveal(conn_replied);
        assert(slots_answered(run[i]));
        assert(replied(run[i].cfg, v.v_heard(id), v.v_emitted(id)));
    }
}

} // verus!
