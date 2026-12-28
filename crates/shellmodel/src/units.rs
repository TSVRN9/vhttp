//! The constants, specs and small lemmas of shell's `units` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::{qs_poll_cids_step, qs_told};
#[cfg(verus_keep_ghost)]
use quic::route::MAX_CONNS;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::fair::{head_pumped, ring_grew, ring_popped};
#[cfg(verus_keep_ghost)]
use crate::flushed::others_kept;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::{rand_of};
use crate::io::{RAND_POOL};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::{allowed_load_err, args::files_of, config_of};
use loader::load::LoadErr;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::compose::slot_tail;
use tls::config::ServerConfig;
use byteq::budget::Budget;
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::Live;
#[allow(unused_imports)]
use quic::conn::MAX_POLL_DGRAMS;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::route::{find_key, SpecTable};
#[allow(unused_imports)]
use quic::conn::RAND_LEN;
#[allow(unused_imports)]
use quic::datagram::MAX_DATAGRAM;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::h3_server_api::{h3s_flush_due, h3s_req_due};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::{pump_step, timeout_step, transmit_step};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_dl_spec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::hs_open;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use crate::wire::sent_of;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::dropped::{pump_less, slot_sound, slots_sound};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::conn_ended;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;

verus! {

/// The invariants every `wf` implies, over the view: T7's per-slot bound (`mem_ok`), the size
/// within `n_max()` (so `X_TURN` bounds every turn), every timer and backlog entry naming a slot (so a due timer or
/// a backlog entry always has a slot step to take), and every connection with work left on the backlog ring (`work_due`), so
/// that the server sleeps on none.
pub open spec fn units_inv(s: SpecServer) -> bool {
    &&& mem_ok(s)
    &&& s.size <= n_max()
    &&& s.backlog.len() <= MAX_CONNS
    &&& forall|c: ConnId| #[trigger] s.timers.contains_key(c) ==> s.slots.contains_key(c)
    &&& forall|i: int| 0 <= i < s.backlog.len() ==> s.slots.contains_key(#[trigger] s.backlog[i])
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) && work_due(s.slots[c].q)
        ==> s.backlog.contains(c)
    &&& slots_inv(s.cfg.reset_key, s.slots, s.timers)
}

/// Connection `q` has work for the shell with no datagram and no timer: bytes received and not yet read, a request held that the
/// application can answer now (C34), response bytes its streams have room for, or its teardown, from Closed until its slot is removed (rule 7).
#[verifier::opaque]
pub open spec fn work_due(q: SpecQuicServer) -> bool {
    ||| q.v_conn_spec().v_phase_spec() is Closed
    ||| q.v_has_backlog_spec()
    ||| h3s_req_due(q.h3s)
    ||| h3s_flush_due(q.h3s)
}

/// The handshake deadline (docs/rca/2026-12-22-handshake-no-deadline.md), per slot: it is `hs_deadline` of the slot's
/// start, and the slot's timer is set no later while the handshake is unfinished, so the timer unit that ends it
/// (`hs_ended`) is due by then. And its connection makes its reset tokens with the server's `key` (`slot_from`).
#[verifier::opaque]
pub open spec fn slots_inv(key: Seq<u8>, slots: Map<ConnId, SpecSlot>, timers: Map<ConnId, u64>) -> bool {
    forall|c: ConnId| #[trigger] slots.contains_key(c) ==> slot_inv(key, slots[c], c, timers)
}

pub open spec fn slot_inv(key: Seq<u8>, s: SpecSlot, c: ConnId, timers: Map<ConnId, u64>) -> bool {
    &&& slot_from(key, s)
    &&& hs_open(s.q) ==> timers.contains_key(c) && timers[c] <= hs_deadline(s.started)
}

/// The view `boot` leaves: the history `[Start { cfg }]`, no slot, the clock at 0 (`lemma_server_ok_boot`'s start).
pub open spec fn booted(s: SpecServer) -> bool {
    &&& s.hist == seq![Ev::Start { cfg: s.cfg }]
    &&& first_view(s)
    &&& !s.stop
}

/// Slot `b` is `a` after one poll of its connection's CID updates.
pub open spec fn swept(a: SpecSlot, b: SpecSlot) -> bool {
    &&& b.addrs == a.addrs
    &&& b.started == a.started
    &&& exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a.q, b.q, out)
}

/// Table `t1` routes no connection ID that `t0` did not.
pub open spec fn cids_fewer(t0: SpecTable, t1: SpecTable) -> bool {
    forall|k: Seq<u8>| #[trigger] find_key(t1.cids, k) is Some ==> find_key(t0.cids, k) is Some
}

/// The poll of `slot`'s CID updates that ends a transmit: a `Unit::Slot` step that adds no connection ID to the table.
pub open spec fn polled_on(m: SpecServer, slot: ConnId, new: SpecServer) -> bool {
    &&& unit_ok(m, Unit::Slot { c: slot }, new)
    &&& new.slots.contains_key(slot)
    &&& swept(m.slots[slot], new.slots[slot])
    &&& cids_fewer(m.route, new.route)
}

/// A transmit unit on `slot`, its poll of the CID updates included.
#[verifier::opaque]
pub open spec fn sent_polled(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    exists|m: SpecServer| #[trigger] sent_ok(old, slot, now, m) && polled_on(m, slot, new)
}

/// What the turn reads of `sent_polled`: the slots and timers of `sent_ok`'s frame, and the datagrams.
pub proof fn lemma_sent_polled(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> (m: SpecServer)
    requires
        sent_polled(old, slot, now, new),
    ensures
        sent_ok(old, slot, now, m),
        polled_on(m, slot, new),
        new.hist == m.hist,
        old.slots.contains_key(slot) && new.slots.contains_key(slot),
        units_frame(old, new, Some(slot)),
        cids_fewer(old.route, new.route),
        new.hist.len() >= old.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
{
    reveal(sent_polled);
    let m = choose|m: SpecServer| #[trigger] sent_ok(old, slot, now, m) && polled_on(m, slot, new);
    lemma_frame_join(old, m, new, Some(slot));
    m
}

/// Two steps that touch one slot are framed like one.
pub proof fn lemma_frame_join(a: SpecServer, b: SpecServer, c: SpecServer, slot: Option<ConnId>)
    requires
        units_frame(a, b, slot),
        units_frame(b, c, slot),
    ensures
        units_frame(a, c, slot),
{
    assert forall|x: ConnId| slot != Some(x) implies (#[trigger] c.slots.contains_key(x) <==> a.slots.contains_key(x)) by {
        assert(b.slots.contains_key(x) <==> a.slots.contains_key(x));
    }
    assert forall|x: ConnId| slot != Some(x) && #[trigger] a.slots.contains_key(x) implies c.slots[x] == a.slots[x] by {
        assert(b.slots.contains_key(x) <==> a.slots.contains_key(x));
    }
    assert forall|x: ConnId| slot != Some(x) implies (#[trigger] c.timers.contains_key(x) <==> a.timers.contains_key(x)) by {
        assert(b.timers.contains_key(x) <==> a.timers.contains_key(x));
    }
    assert forall|x: ConnId| slot != Some(x) && #[trigger] a.timers.contains_key(x) implies c.timers[x] == a.timers[x] by {
        assert(b.timers.contains_key(x) <==> a.timers.contains_key(x));
    }
    if c.backlog != a.backlog {
        reveal(backlog_kept);
        assert forall|x: ConnId| slot != Some(x) implies (#[trigger] c.backlog.contains(x) <==> a.backlog.contains(x)) by {
            assert(b.backlog.contains(x) <==> a.backlog.contains(x));
        }
    }
}

/// A timer is due at `now`.
pub open spec fn timer_due(s: SpecServer, now: u64) -> bool {
    exists|c: ConnId| #[trigger] s.timers.contains_key(c) && s.timers[c] <= now
}

/// `deadline`'s result: the earliest timer, or `None` when there is none.
pub open spec fn deadline_ok(s: SpecServer, r: Option<u64>) -> bool {
    match r {
        None => forall|c: ConnId| !(#[trigger] s.timers.contains_key(c)),
        Some(t) => (exists|c: ConnId| #[trigger] s.timers.contains_key(c) && s.timers[c] == t) && forall|c: ConnId|
            #[trigger] s.timers.contains_key(c) ==> t <= s.timers[c],
    }
}

/// The bytes a stretch of units sent: the `Sent` events after `old`'s history.
pub open spec fn sent_since(old: SpecServer, new: SpecServer) -> nat {
    sent_bytes(new.hist.subrange(old.hist.len() as int, new.hist.len() as int))
}

/// Slot `c`'s timer is due.
pub open spec fn slot_due(s: SpecServer, c: ConnId, now: u64) -> bool {
    s.timers.contains_key(c) && s.timers[c] <= now
}

/// A unit's result: the slot `transmit` runs on, and its tail's slot and views (`slot_tail`: the shell's own calls
/// after the main step, `Unit::Slot` steps from the view after the main step, `vs[0]`, to the unit's last view).
pub type UnitOut = (Option<ConnId>, Ghost<ConnId>, Ghost<Seq<SpecServer>>);

/// What a backlog step's views `vs` (`slot_tail`) did for connection `c` beyond the step's own progress (`pump_step`): the
/// next request was answered, unless at some view none was due; and a connection Closed when the step ended is gone, or else
/// retired with its CID updates polled, and kept only by a backlog, which the next step makes smaller.
#[verifier::opaque]
pub open spec fn tail_served(c: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& exists|j: int| 0 <= j < vs.len() && #[trigger] request_met(c, vs, j)
    &&& vs[0].slots.contains_key(c) && vs[0].slots[c].q.v_conn_spec().v_phase_spec() is Closed && vs.last().slots.contains_key(c)
        ==> torn(vs.last().slots[c].q) && vs.last().slots[c].q.v_has_backlog_spec()
}

/// A Closed connection of which only a backlog can be left (`units_g::tail_view::drained` is this without one): retired, its CID
/// updates polled, its reset tokens in sync.
pub open spec fn torn(q: SpecQuicServer) -> bool {
    &&& q.v_conn_spec().v_phase_spec() is Closed
    &&& q.v_conn_spec().v_closed_retired()
    &&& q.v_conn_spec().v_updates_spec().len() == 0
    &&& q.v_conn_spec().v_tokens_in_sync()
}

/// At view `j` of `vs` connection `c` has no request due, or the step from it answers the next.
pub open spec fn request_met(c: ConnId, vs: Seq<SpecServer>, j: int) -> bool {
    ||| !vs[j].slots.contains_key(c) || !h3s_req_due(vs[j].slots[c].q.h3s)
    ||| j + 1 < vs.len() && vs[j + 1].slots.contains_key(c) && shell_answered(vs[j].slots[c].q, vs[j + 1].slots[c].q)
}

/// The unit whose views are `vs` moved no connection from `old` on but `c`, and answered its next request, unless at some view none was
/// due; or it moved none.
#[verifier::opaque]
pub open spec fn unit_served(old: SpecServer, c: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& vs.len() > 0
    &&& others_kept(old, Some(c), vs.last())
    &&& vs.len() == 1 && vs[0].slots == old.slots || exists|j: int| 0 <= j < vs.len() && #[trigger] request_met(c, vs, j)
}

/// The tail of a unit's result `r` ends at `new`.
pub open spec fn tail_ok(r: UnitOut, new: SpecServer) -> bool {
    &&& slot_tail(r.1@, r.2@)
    &&& r.2@.last() == new
}

} // verus!
