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
//! - N5 `lemma_caps`, `lemma_poll_cap`: the CID updates the connection holds, and the updates one `poll_cid_updates`
//!   returns, are bounded (its cost, and the route operations they make, rule 7; `conn_step_poll_cid_updates` bounds
//!   the returned ones only from below).
//! - N6 `ev_cap`: the events one call returns are bounded (the handler's work per unit, rule 7).
//! - N7 `qs_paths`: a connection sends only on a path it has received on (RFC 9000 §9, aud-s6): `transmit_step`'s
//!   path is one the shell holds an address for; a transmit that sends nothing adds none.
//! - N8 `lemma_drained_droppable`: teardown ends: a Closed, retired, drained connection is droppable.
//! - N9 `lemma_issues` (SCT-R10): the CIDs a call issues (the `Add`s it logs) come from its random input's CID ranges
//!   (`rand_ranges`: the first 8 bytes of each of the four 24-byte slices opening a pool's first 96 bytes), `accept`'s
//!   also from the client's DCID, which it always registers; distinct ranges give distinct CIDs; a call without random
//!   input issues none.
//! - N11 `cid_routed`, `lemma_routed` (SCT-R10): the CIDs the table holds for the connection once its polled updates
//!   are applied: a poll returns its log exactly and leaves no `Add` logged, removes only routed CIDs, each once,
//!   before any add, and leaves at most `PER_CONN` routed; `accept` starts with none; no other call moves them.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{initial_od, shell_moved, shell_sent, slot_droppable};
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
use quictls::api::{qs_events, qs_poll_cids_step, x_qs_call};
#[allow(unused_imports)]
use quic::route::CidUpdate;
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::*;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// N4's bound: the held events' load at a call (`qs_events`): their data bytes, at most `EV_DATA_CAP` (the provider's
/// bound, NEEDS; the events themselves at most `EV_CALL_CAP`).
pub const QS_EVENTS_CAP: u64 = 0x10_0000;

/// N5's bound: the updates one poll returns (`CID_UPDATES_CAP`, the provider's bound, NEEDS).
pub const UPDATES_CAP: u64 = 34;

/// N6's bound: the events one call returns.
pub const EV_CALL_CAP: u64 = 612;

/// The connection's CID update log (N5).
pub open spec fn qlog(v: SpecQuicServer) -> Seq<CidUpdate> {
    v.v_conn_spec().v_updates_spec()
}

pub open spec fn no_adds(l: Seq<CidUpdate>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is Add)
}

/// N9's ranges of one 129-byte part.
pub open spec fn part_ranges(part: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(4, |m: int| part.subrange(24 * m, 24 * m + 8))
}

/// N9's ranges of a call's random input: the connection's part, the refeed's, the completion's.
pub open spec fn rand_ranges(r: SpecRand) -> Seq<Seq<u8>> {
    part_ranges(r.conn) + part_ranges(r.refeed) + part_ranges(r.complete)
}

/// N9's clause for one call whose random input has CID ranges `ks`: from a log without `Add`s, every `Add` it leaves
/// is one of `ks`, and no two share a key when the ranges are distinct.
pub open spec fn issues_from(l0: Seq<CidUpdate>, l1: Seq<CidUpdate>, ks: Seq<Seq<u8>>) -> bool {
    no_adds(l0) ==> {
        &&& forall|i: int| 0 <= i < l1.len() && (#[trigger] l1[i]) is Add ==> ks.contains(l1[i]->Add_0@)
        &&& ks.no_duplicates() ==> forall|i: int, j: int|
            0 <= i < j < l1.len() && (#[trigger] l1[i]) is Add && (#[trigger] l1[j]) is Add ==> l1[i]->Add_0@
                != l1[j]->Add_0@
    }
}

/// N11's clause for one poll returning `out`, from routed CIDs `s0` to `s1`: every `Remove` before every `Add`, each
/// removed CID routed and removed once, `s1` is `s0` less the removed plus the added, at most `PER_CONN` of them.
pub open spec fn polled(s0: Set<Seq<u8>>, out: Seq<CidUpdate>, s1: Set<Seq<u8>>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < out.len() && (#[trigger] out[i]) is Add ==> !((#[trigger] out[j]) is Remove)
    &&& forall|i: int| 0 <= i < out.len() && (#[trigger] out[i]) is Remove ==> s0.contains(out[i]->Remove_0@)
    &&& forall|i: int, j: int|
        0 <= i < j < out.len() && (#[trigger] out[i]) is Remove && (#[trigger] out[j]) is Remove ==> out[i]->Remove_0@
            != out[j]->Remove_0@
    &&& forall|x: Seq<u8>|
        #[trigger] s1.contains(x) == ((s0.contains(x) && !(exists|i: int|
            0 <= i < out.len() && (#[trigger] out[i]) is Remove && out[i]->Remove_0@ == x)) || (exists|i: int|
            0 <= i < out.len() && (#[trigger] out[i]) is Add && out[i]->Add_0@ == x))
    &&& s1.len() <= quic::route::PER_CONN
}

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

    /// N5, the poll's half: one poll returns at most `UPDATES_CAP` updates.
    proof fn lemma_poll_cap(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>)
        requires
            qs_inv(old),
            qs_poll_cids_step(old, new, out),
        ensures
            out.len() <= UPDATES_CAP,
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
            (exists|now: u64, out: Seq<u8>| #[trigger] transmit_step(old, now, new, None, out)) ==> Self::qs_paths(
                new,
            ).subset_of(Self::qs_paths(old)),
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

    /// N9 (SCT-R10, closest to quinn's `new_cid`, whose CIDs are the endpoint's random draws).
    proof fn lemma_issues(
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
        p: Option<PathId>,
        o: Seq<u8>,
    )
        ensures
            receive_step(old, d, path, now, r, new, ev) ==> issues_from(qlog(old), qlog(new), rand_ranges(r)),
            timeout_step(old, now, rand, new, ev) ==> issues_from(qlog(old), qlog(new), part_ranges(rand)),
            pump_step(old, now, r, new, ev, prog) ==> issues_from(qlog(old), qlog(new), rand_ranges(r)),
            quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(old, new, d, now, Seq::empty(), ev)
                ==> issues_from(qlog(old), qlog(new), Seq::empty()),
            transmit_step(old, now, new, p, o) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
            shell_sent(old, new) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
            accepted_ok(d, path, now, r, tp, Some(new), ev) ==> initial_od(d) is Some && issues_from(
                Seq::empty(),
                qlog(new),
                rand_ranges(r).push(initial_od(d)->Some_0),
            ) && exists|i: int|
                0 <= i < qlog(new).len() && (#[trigger] qlog(new)[i]) is Add && qlog(new)[i]->Add_0@ == initial_od(
                    d,
                )->Some_0,
    ;

    /// N11: the CIDs the table holds for this connection once its polled updates are applied.
    spec fn cid_routed(v: SpecQuicServer) -> Set<Seq<u8>>;

    /// N11.
    proof fn lemma_routed(
        old: SpecQuicServer,
        new: SpecQuicServer,
        out: Seq<CidUpdate>,
        d: Seq<u8>,
        path: PathId,
        now: u64,
        r: SpecRand,
        rand: Seq<u8>,
        ev: Seq<AppEvent>,
        prog: (nat, nat, nat),
        tp: quic::tp::TransportParams,
        p: Option<PathId>,
        o: Seq<u8>,
    )
        ensures
            qs_poll_cids_step(old, new, out) ==> out == qlog(old) && no_adds(qlog(new)) && polled(
                Self::cid_routed(old),
                out,
                Self::cid_routed(new),
            ),
            accepted_ok(d, path, now, r, tp, Some(new), ev) ==> Self::cid_routed(new) == Set::<Seq<u8>>::empty(),
            receive_step(old, d, path, now, r, new, ev) || timeout_step(old, now, rand, new, ev) || pump_step(
                old,
                now,
                r,
                new,
                ev,
                prog,
            ) || quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(old, new, d, now, Seq::empty(), ev)
                || transmit_step(old, now, new, p, o) || shell_sent(old, new) ==> Self::cid_routed(new)
                == Self::cid_routed(old),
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
