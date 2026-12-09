//! What the generic `Units` consumer needs of `QuicServerApi` beyond its frozen text (UNITS-C, RCA C32,
//! docs/rca/2026-12-09-interface-gaps-at-fill.md): the batch of provider clauses, as a trait the consumer is proved
//! against. Each item is an obligation the provider discharges (fill QT-*/QS-G), not a premise: nothing here is
//! trusted, and once `QuicServerApi` states an item, the item leaves this trait and `UnitsG` takes it from there.
//!
//! Items (each with the clause wanted; the report's batch cites the RFC or rule):
//! - N1 `is_closed`: teardown needs to know when the connection reached Closed (rule 7: retire, drain, drop).
//! - N2 `is_established`: T6's handshake count (`handshakes`), kept in O(1) per call (aud-F14: no walk).
//! - N3 `is_droppable`: `slot_droppable`, the precondition of `drop_empty`, decided in O(1).
//! - N4 `lemma_events_cap`: the events the connection holds for h3 (`qs_events`) are bounded, so the costs of
//!   `receive`, `on_timeout`, `pump_backlog` and `on_reset_candidate` are constants within a unit's share (rule 7).
//! - N5 `lemma_updates_cap`: the CID updates one `poll_cid_updates` returns are bounded (its cost, and the route
//!   operations they make, rule 7).
//! - N6 `ev_cap`: the events one call returns are bounded (the handler's work per unit, rule 7).
//! - N7 `qs_paths`: a connection sends only on a path it has received on (RFC 9000 §9, aud-s6): `transmit_step`'s
//!   path is one the shell holds an address for.
//! - N8 `lemma_drained_droppable`: teardown ends: a Closed, retired, drained connection is droppable.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{shell_moved, slot_droppable};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_inv;
use byteq::budget::Budget;
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{qs_events, x_qs_call};
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::*;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// N4's bound: the held events' load at a call (`qs_events`), at most a datagram's (what `cost::x_unit_extras`
/// already assumed).
pub const QS_EVENTS_CAP: u64 = 1200;

/// N5's bound: the updates one poll returns (`quic::conn::log::CID_UPDATES_CAP`).
pub const UPDATES_CAP: u64 = 2 + 2 * 8;

/// N6's bound: the events one call returns.
pub const EV_CALL_CAP: u64 = 612;

pub trait QsNeeds<'a>: QuicServerApi<'a> {
    /// N7: the paths the connection has received on.
    spec fn qs_paths(v: SpecQuicServer) -> Set<PathId>;

    /// N1.
    fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == (self.view().v_conn_spec().v_phase_spec() is Closed),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    ;

    /// N2.
    fn is_established(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == self.view().v_conn_spec().v_live(PacketKind::OneRtt),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    ;

    /// N3.
    fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_qs_call(self.mem_len()),
        ensures
            r == slot_droppable(self.view()),
            old(b).n() - final(b).n() <= x_qs_call(self.mem_len()),
    ;

    /// N4 and N5 (`lemma_wf`'s, in the provider's text).
    proof fn lemma_caps(&self)
        requires
            self.wf(),
        ensures
            qs_events(self.view()) <= QS_EVENTS_CAP,
            self.view().v_conn_spec().v_updates_spec().len() <= UPDATES_CAP,
    ;

    /// N6 (each event-returning relation's clause, in the provider's text).
    proof fn lemma_ev_cap(
        old: SpecQuicServer,
        new: SpecQuicServer,
        d: Seq<u8>,
        path: PathId,
        now: u64,
        r: SpecRand,
        rand: Seq<u8>,
        ev: Seq<AppEvent>,
        prog: (nat, nat, nat),
        tp: quic::tp::TransportParams,
    )
        requires
            receive_step(old, d, path, now, r, new, ev) || timeout_step(old, now, rand, new, ev) || pump_step(
                old,
                now,
                r,
                new,
                ev,
                prog,
            ) || quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(old, new, d, now, Seq::empty(), ev)
                || accepted_ok(d, path, now, r, tp, Some(new), ev),
        ensures
            ev.len() <= EV_CALL_CAP,
    ;

    /// N7: `accept` holds its path only; `receive` adds at most its path; `transmit` sends on a held path; every
    /// other relation the shell drives (`timeout_step`, `pump_step`, the reset candidate's, and `shell_moved`'s) adds
    /// none.
    proof fn lemma_paths(old: SpecQuicServer, new: SpecQuicServer, path: PathId)
        ensures
            (exists|d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                #[trigger] accepted_ok(d, path, now, r, tp, Some(new), ev)) ==> Self::qs_paths(new).subset_of(
                set![path],
            ),
            (exists|d: Seq<u8>, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(
                old,
                d,
                path,
                now,
                r,
                new,
                ev,
            )) ==> Self::qs_paths(new).subset_of(Self::qs_paths(old).insert(path)),
            (exists|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, Some(path), out)) ==> Self::qs_paths(
                old,
            ).contains(path) && Self::qs_paths(new) == Self::qs_paths(old),
            (exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev))
                ==> Self::qs_paths(new).subset_of(Self::qs_paths(old)),
            (exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(
                old,
                now,
                r,
                new,
                ev,
                p,
            )) ==> Self::qs_paths(new).subset_of(Self::qs_paths(old)),
            (exists|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
                quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(old, new, tail, now, Seq::empty(), ev))
                ==> Self::qs_paths(new).subset_of(Self::qs_paths(old)),
            shell_moved(old, new) ==> Self::qs_paths(new).subset_of(Self::qs_paths(old)),
    ;

    /// N8 (teardown ends, rule 7): a Closed, retired connection with nothing backlogged and its CID updates polled
    /// is droppable, so the drain the backlog ring schedules ends in `drop_empty`.
    proof fn lemma_drained_droppable(v: SpecQuicServer)
        requires
            qs_inv(v),
            v.v_conn_spec().v_phase_spec() is Closed,
            v.v_conn_spec().v_closed_retired(),
            !v.v_has_backlog_spec(),
            v.v_conn_spec().v_updates_spec().len() == 0,
        ensures
            slot_droppable(v),
    ;
}

} // verus!
