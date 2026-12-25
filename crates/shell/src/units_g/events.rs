//! The drop of the event list a connection call returns (sweep item S7): the shell gives the application nothing from
//! it (the handler takes its requests from `QuicServerApi::next_request`, C34), so every unit drops it whole, each
//! event's buffers freed and each slot visited, charged.
use vstd::prelude::*;

use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
#[cfg(verus_keep_ghost)]
use h3::head::c_index_drop;
#[cfg(verus_keep_ghost)]
use h3::qpack::section::c_section_drop;
use h3::conn::Output;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::qs_ev_cap;

verus! {

/// `qs_ev_cap()`, exec: the slots of the longest event list one connection call returns (N6).
pub const QS_EV_CAP: u64 = 7 * quic::streams::EV_CAP as u64;

/// One event's drop: the step and its largest buffers, a request head's.
pub open spec fn c_ev_drop() -> nat {
    1 + c_section_drop() + c_index_drop()
}

/// Dropping an event list of `n` slots, each filled: its events, its slots' visits and its buffer's free.
pub open spec fn x_ev_drop(n: nat) -> nat {
    n * c_ev_drop() + n + 1
}

/// The values `x_ev_drop` is used at: a refused or sent call's empty list, and the longest list, inside the route
/// removal's share of `x_finish()`, which a unit that keeps its slot never spends.
pub proof fn lemma_ev_drop_values()
    ensures
        QS_EV_CAP == qs_ev_cap(),
        x_ev_drop(0) == 1,
        x_ev_drop(QS_EV_CAP as nat) <= 0x20_0000,
{
    assert(QS_EV_CAP == qs_ev_cap()) by (compute);
    assert(c_ev_drop() <= 400) by (compute);
    assert(QS_EV_CAP == 2352) by (compute);
    assert(2352 * c_ev_drop() <= 2352 * 400) by (nonlinear_arith)
        requires
            c_ev_drop() <= 400,
    ;
    assert(0 * c_ev_drop() == 0) by (nonlinear_arith);
}

/// Drops one event's buffers.
fn drop_event(e: AppEvent, Tracked(b): Tracked<&mut Budget>)
    requires
        old(b).n() >= c_ev_drop(),
    ensures
        1 <= old(b).n() - final(b).n() <= c_ev_drop(),
        e matches AppEvent::H3(Output::Request { .. }) ==> old(b).n() - final(b).n() == c_ev_drop(),
        e matches AppEvent::H3(Output::RequestEnd { .. }) ==> old(b).n() - final(b).n() == c_ev_drop(),
        e matches AppEvent::H3(Output::RequestBody { .. }) ==> old(b).n() - final(b).n() == 2,
        e matches AppEvent::H3(Output::StreamWrite { .. }) ==> old(b).n() - final(b).n() == 2,
        e matches AppEvent::H3(Output::ResetStream { .. }) ==> old(b).n() - final(b).n() == 1,
        e matches AppEvent::H3(Output::StopSending { .. }) ==> old(b).n() - final(b).n() == 1,
        e matches AppEvent::H3(Output::CloseConnection { .. }) ==> old(b).n() - final(b).n() == 1,
        e is Aborted ==> old(b).n() - final(b).n() == 1,
        final(b).asked() <= old(b).asked(),
{
    tick(Tracked(b), 1);
    match e {
        AppEvent::H3(Output::Request { stream_id: _, head }) => head.discard(Tracked(b)),
        AppEvent::H3(Output::RequestEnd { stream_id: _, trailers }) => trailers.discard(Tracked(b)),
        // One byte buffer (`u8` is its own slot: no slot has drop glue), one free.
        AppEvent::H3(Output::RequestBody { stream_id: _, data: _ }) => tick(Tracked(b), 1),
        AppEvent::H3(Output::StreamWrite { stream_id: _, data: _, fin: _ }) => tick(Tracked(b), 1),
        // No buffer. Named, with every field, so that a new variant or field does not compile until its drop is charged.
        AppEvent::H3(Output::ResetStream { stream_id: _, code: _ }) => {},
        AppEvent::H3(Output::StopSending { stream_id: _, code: _ }) => {},
        AppEvent::H3(Output::CloseConnection { code: _ }) => {},
        AppEvent::Aborted(_) => {},
    }
}

/// Drops the event list `ev` of at most `cap` slots.
pub fn drop_events(ev: CapVec<AppEvent>, cap: u64, Tracked(b): Tracked<&mut Budget>)
    requires
        ev.wf(),
        ev.cap() <= cap,
        cap <= QS_EV_CAP,
        old(b).n() >= x_ev_drop(cap as nat),
    ensures
        ev@.len() + cap + 1 <= old(b).n() - final(b).n() <= x_ev_drop(cap as nat),
        final(b).asked() <= old(b).asked(),
{
    let mut ev = ev;
    let ghost n = ev@.len();
    let ghost b0 = b.n();
    proof {
        ev.lemma_wf();
        assert(n * c_ev_drop() <= cap * c_ev_drop()) by (nonlinear_arith)
            requires
                n <= cap,
        ;
        assert((n - n) * c_ev_drop() == 0) by (nonlinear_arith);
    }
    while let Some(e) = CapVec::pop(&mut ev)
        invariant
            b.asked() <= old(b).asked(),
            ev.wf(),
            ev@.len() <= n,
            n * c_ev_drop() <= cap * c_ev_drop(),
            b0 >= x_ev_drop(cap as nat),
            n - ev@.len() <= b0 - b.n() <= (n - ev@.len()) * c_ev_drop(),
        ensures
            ev@.len() == 0,
        decreases ev@.len(),
    {
        proof {
            let k = n - ev@.len();
            let x = c_ev_drop() as int;
            assert((k - 1) * x + x == k * x) by (nonlinear_arith);
            assert(k * x <= n * x) by (nonlinear_arith)
                requires
                    k <= n,
                    x >= 0,
            ;
        }
        drop_event(e, Tracked(b));
    }
    // `ev`, emptied, drops at the end of this fn: its slots visited and its buffer freed (`cap() + 1`, ruling 13).
    tick(Tracked(b), cap + 1);
}

} // verus!
