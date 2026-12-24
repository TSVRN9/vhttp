//! What the generic `Units` consumer needs of `QuicServerApi` beyond its frozen text (UNITS-C, RCA C32,
//! docs/rca/2026-12-09-interface-gaps-at-fill.md): the batch of provider clauses, as a trait the consumer is proved
//! against. Each item is an obligation the provider discharges (fill QT-*/QS-G), not a premise: nothing here is
//! trusted, and once `QuicServerApi` states an item, the item leaves this trait and `UnitsG` takes it from there.
//!
//! Items (each with the clause wanted; the report's batch cites the RFC or rule):
//! - N1-N5 (`is_closed`, `is_established`, `is_droppable`, `lemma_wf`'s bounds on `qs_events` and on the CID update
//!   log) are `QuicServerApi`'s since phase-sc 14049c99 and left this trait; the poll's bound follows from N11 (a poll
//!   returns its log) and `lemma_wf`'s. N6 (`ev.len() <= qs_ev_cap()` in each event-returning step relation) and N8
//!   (`quictls::api::lemma_drained_droppable`) are `QuicServerApi`'s since phase-sc 287a2624 (NEEDS-2).
//! - N7 `qs_paths`: a connection sends only on a path it has received on (RFC 9000 §9, aud-s6): `transmit_step`'s
//!   path is one the shell holds an address for; a transmit that sends nothing adds none.
//! - N9 `lemma_issues` (SCT-R10): the CIDs a call issues (the `Add`s it logs) come from its random input's CID ranges
//!   (`rand_ranges`: the first 8 bytes of each of the four 24-byte slices opening a pool's first 96 bytes), `accept`'s
//!   also from the client's DCID, which it always registers; distinct ranges give distinct CIDs; a call without random
//!   input issues none.
//! - N11 `cid_routed`, `cid_clean`, `lemma_routed` (SCT-R10, ruling COORD-R5): the CIDs the table holds for the
//!   connection once its polled updates are applied in order. A poll returns its log then token updates only and
//!   leaves no `Add` logged; the routed CIDs become the updates' in-order fold (`quic::conn::route_fold`). While every
//!   poll took a fresh log (each `Add` of a CID not routed at its point: `cid_clean`, which the shell's fresh draws
//!   keep), the updates are valid: each `Remove` unroutes a routed CID and at most `PER_CONN` are routed after every
//!   update (`route_valid`). `accept` starts with none, clean; no other call moves them.
//! - N12 `lemma_issued_routed`: a connection ID the connection has issued, retired or not, is one of `cid_routed` once
//!   its log is polled, so a Stateless Reset is never made for it (`lemma_unissued`, RFC 9000 §11, §21.11).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{holds_id, part_step, initial_od, shell_moved, shell_sent, slot_droppable};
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
use quictls::api::{qs_events, qs_poll_cids_step, x_qs_call, polled_out};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{log_fresh, route_fold, route_valid};
#[allow(unused_imports)]
use quic::route::CidUpdate;
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::*;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// The held events' load at a call (`qs_events`), `QuicServerApi::lemma_wf`'s `qs_events_cap`: one unit per event
/// (`EV_CAP`, 336) and their data bytes (`EV_DATA_CAP`, 0x10_0000).
pub const QS_EVENTS_CAP: u64 = 0x10_0150;

/// The CID log one poll takes, at most `CID_UPDATES_CAP` (`QuicServerApi::lemma_wf`).
pub const UPDATES_CAP: u64 = 18;

/// The updates one poll returns: the log and at most `2 * PEER_CID_CAP` token updates (`polled_out`).
pub const POLL_OUT_CAP: u64 = UPDATES_CAP + 2 * quic::cid::PEER_CID_CAP;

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

/// N11's clause for one poll returning `out`, from routed CIDs `s0` to `s1`: `s1` is the updates' in-order fold over
/// `s0`, each `Remove` unrouting a CID routed at its point and at most `PER_CONN` routed after every update.
pub open spec fn polled(s0: Set<Seq<u8>>, out: Seq<CidUpdate>, s1: Set<Seq<u8>>) -> bool {
    &&& s1 == route_fold(s0, out)
    &&& route_valid(s0, out)
}

/// Every ID the table routes to the connection is its own (`own_id`), and its log adds none: how a unit leaves it.
pub open spec fn rested<'a, S: QsNeeds<'a>>(q: SpecQuicServer) -> bool {
    no_adds(qlog(q)) && named::<S>(q)
}

#[verifier::opaque]
pub open spec fn named<'a, S: QsNeeds<'a>>(q: SpecQuicServer) -> bool {
    forall|x: Seq<u8>| #[trigger] S::cid_routed(q).contains(x) ==> quictls::drawn::own_id(q, x)
}

/// A send, a retire or an answer keeps it.
pub proof fn lemma_rested_kept<'a, S: QsNeeds<'a>>(a: SpecQuicServer, z: SpecQuicServer)
    requires
        rested::<S>(a),
        S::cid_routed(z) == S::cid_routed(a),
        no_adds(qlog(z)),
        shell_sent(a, z) || exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(a, now, z, p, o),
    ensures
        rested::<S>(z),
{
    reveal(named);
    assert forall|x: Seq<u8>| #[trigger] S::cid_routed(z).contains(x) implies quictls::drawn::own_id(z, x) by {
        assert(S::cid_routed(a).contains(x));
        quictls::drawn::lemma_own_kept(a, z, x);
    }
}

pub trait QsNeeds<'a>: QuicServerApi<'a> {
    /// N7: the paths the connection has received on.
    spec fn qs_paths(v: SpecQuicServer) -> Set<PathId>;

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
            (exists|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(old, tail, now, new, ev))
                ==> Self::qs_paths(new).subset_of(Self::qs_paths(old)),
            shell_moved(old, new) ==> Self::qs_paths(new).subset_of(Self::qs_paths(old)),
    ;

    /// A stopping server's step (`part_step`) adds no path, issues no CID and leaves the routed ones.
    proof fn lemma_part(old: SpecQuicServer, new: SpecQuicServer, end: bool, now: u64)
        ensures
            part_step(old, end, now, new) ==> {
                &&& Self::qs_paths(new).subset_of(Self::qs_paths(old))
                &&& issues_from(qlog(old), qlog(new), Seq::empty())
                &&& Self::cid_routed(new) == Self::cid_routed(old)
                &&& Self::cid_clean(new) == Self::cid_clean(old)
            },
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
            quictls::api::qs_reset_step(old, d, now, new, ev) ==> issues_from(qlog(old), qlog(new), Seq::empty()),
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

    /// N11: every poll so far took a fresh log.
    spec fn cid_clean(v: SpecQuicServer) -> bool;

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
            qs_poll_cids_step(old, new, out) ==> polled_out(qlog(old), out) && no_adds(qlog(new)) && Self::cid_routed(
                new,
            ) == route_fold(Self::cid_routed(old), out) && Self::cid_clean(new) == (Self::cid_clean(old) && log_fresh(
                Self::cid_routed(old),
                qlog(old),
            )),
            qs_poll_cids_step(old, new, out) && Self::cid_clean(old) && log_fresh(Self::cid_routed(old), qlog(old))
                ==> route_valid(Self::cid_routed(old), out),
            accepted_ok(d, path, now, r, tp, Some(new), ev) ==> Self::cid_routed(new) == Set::<Seq<u8>>::empty()
                && Self::cid_clean(new),
            receive_step(old, d, path, now, r, new, ev) || timeout_step(old, now, rand, new, ev) || pump_step(
                old,
                now,
                r,
                new,
                ev,
                prog,
            ) || quictls::api::qs_reset_step(old, d, now, new, ev) || transmit_step(old, now, new, p, o) || shell_sent(old, new) ==> Self::cid_routed(new)
                == Self::cid_routed(old) && Self::cid_clean(new) == Self::cid_clean(old),
    ;

    /// After a poll, the connection rests.
    proof fn lemma_polled_rests(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>)
        requires
            qs_poll_cids_step(old, new, out),
            qs_inv(new),
            quic::api::conn::conn_inv(new.v_conn_spec()),
            Self::cid_clean(new),
        ensures
            forall|x: Seq<u8>| #[trigger] Self::cid_routed(new).contains(x) ==> quictls::drawn::own_id(new, x),
    ;

    /// N12, and of each ID the connection drew, and of the client's first while it is in use.
    proof fn lemma_issued_routed(v: SpecQuicServer, key: Seq<u8>, x: Seq<u8>)
        requires
            qs_inv(v),
            quictls::api::qs_resets_with(v, key),
            Self::cid_clean(v),
            no_adds(qlog(v)),
            holds_id(v, x),
        ensures
            Self::cid_routed(v).contains(x),
    ;
}

} // verus!
