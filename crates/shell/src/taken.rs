//! What the run says of each datagram in the history: every one received was taken up by the connection it names, or there is
//! a stated reason it was not (`taken`); every one sent is a connection's own, or the one answer an RFC gives to the datagram
//! before it (`sent_in`). These are clauses E4, MC-4 and B11 of the master statement (docs/master-theorem.md) over the
//! server's views: `run_ok` gives both at every event of the history (`lemma_taken`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::ended::{ends_ok, lemma_ends};
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crate::slot_paths::{lemma_slots_on_paths, slots_on_paths};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::refusal::refusal_of;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::initial_of;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::allowed_accept_err;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::handshake::local_tp_ok;
use quic::route::{ConnId, SpecRoute, MAX_CONNS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::stateless::{rfc_reset_answer, rfc_reset_dcid};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_drops::drops_told;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::{accept_keys, accepted_ok, receive_step};
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

// =====================================================================================================================
// E4, MC-4: every datagram is taken up
// =====================================================================================================================

/// Datagram `d` opens a connection: `accept` has no reason to refuse it (`allowed_accept_err`: it holds 1200 bytes, its first
/// packet opens as an Initial under the keys of its own Destination Connection ID, of 8 bytes or more), whatever the
/// server's own transport parameters are.
pub open spec fn opens_first(d: Seq<u8>) -> bool {
    forall|tp: quic::tp::TransportParams| local_tp_ok(tp@) ==> !#[trigger] allowed_accept_err(d, tp, accept_keys(d))
}

/// The server has room for a new connection: it was not asked to stop, a slot is free, and the handshakes in progress are under
/// `RETRY_THRESHOLD`.
pub open spec fn has_room(s: SpecServer) -> bool {
    !s.stop && s.slots.dom().len() < MAX_CONNS && handshakes(s).len() < RETRY_THRESHOLD
}

/// The datagram `d` for connection `c`: each packet of it that opens under the keys the connection holds is the next in the connection's
/// log, or was dropped for a reason that RFC 9000 or RFC 9001 gives, read off its logs (`quic::api_spec::refusals::dropped_for`: not
/// its ID, address or keys; the connection ended; a number received before, or too old to tell). Or `from` is a further
/// address than it keeps, or the datagram came to another address of the server's than the connection's.
pub open spec fn drops_known(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, new: SpecServer) -> bool {
    ||| shut_out(old.slots[c], from)
    ||| exists|path: PathId| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] drops_told(old.slots[c].q, new.slots[c].q, d, path, now)
}

/// What unit `u` did with the datagram `d` from `from`, received at `now`. Dispatched by the table (`dispatch_ok`): opened by
/// the connection it names, with every packet that opens processed (`receive_step`); and one that opens a new connection makes
/// one, or is answered with a Retry, if the server has room and its token, if it has one of ours, is good. Or dropped, only
/// because the turn's random draw held no connection ID that is free (`starved`).
pub open spec fn took(old: SpecServer, u: Unit, new: SpecServer, d: Seq<u8>, from: Addr, now: u64) -> bool {
    match u {
        Unit::Datagram { d: d1, from: f1, now: n1, rnd } => {
            &&& d1 == d && f1 == from && n1 == now
            &&& dispatch_ok(old, d, from, now, rnd, new)
            &&& route_spec(old.route, d) matches SpecRoute::Existing(c) ==> old.slots.contains_key(c) ==> drops_known(old, c, d, from, now, new)
            &&& shell_route(old, d, from) is NewInitial && opens_first(d) && has_room(old) && !(token_of(old, d, from, now) is Stale)
                ==> accepted(old, d, from, now, rnd, new) || retry_sent(old, d, from, now, rnd, new)
        },
        Unit::Dropped { d: d1, from: f1, now: n1, pool } => d1 == d && f1 == from && n1 == now && starved(
            pool,
            old.route,
            draw_od(old.route, d),
        ),
        _ => false,
    }
}

/// Event `i` of `h` is a datagram that some unit of the run took up (`took`), from the view whose history is all before it.
pub open spec fn taken(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> bool {
    h[i] matches Ev::Recv { now, from, bytes } ==> exists|k: int|
        0 <= k < units.len() && (#[trigger] run[k]).hist == h.take(i) && took(run[k], units[k], run[k + 1], bytes, from, now)
}

// =====================================================================================================================
// B11: every datagram sent has its cause
// =====================================================================================================================

/// Event `i` of the new view's history is a datagram connection `slot` gave to `transmit` at `now`, sent to the address of the
/// path it is for (`sent_at`).
pub open spec fn sent_on(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, i: int) -> bool {
    old.slots.contains_key(slot) && exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>|
        sends_chain(old, slot, now, new, chain, paths) && #[trigger] sent_at(
            new.hist,
            old.hist.len() as int,
            old.slots[slot],
            now,
            paths,
            chain,
            i - old.hist.len(),
        )
}

/// `bytes` is the close that refuses client Initial `d`, which `old` had a reason to send (`theorem::refused_sent`).
#[verifier::opaque]
pub open spec fn refused_by(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, bytes: Seq<u8>) -> bool {
    &&& unissued(old, initial_of(d)->Some_0.0)
    &&& bytes == refusal_of(d, token_of(old, d, from, now) is Stale) && bytes.len() <= d.len()
    &&& token_of(old, d, from, now) is Stale || !has_room(old)
}

/// The datagram `bytes` that unit `u` sent to `to` at `now`, event `i` of the new view's history: one of a
/// connection's (`sent_on`); or the one answer to the datagram received just before it, to where
/// that came from: a Version Negotiation packet (RFC 9000 §6.1), a Retry (§8.1.2) or a Stateless Reset (§10.3), the last only
/// for a connection ID no connection has issued (`unissued`), and no connection made.
pub open spec fn sent_by(old: SpecServer, u: Unit, new: SpecServer, i: int) -> bool {
    match u {
        Unit::Transmit { slot, now } => sent_on(old, slot, now, new, i),
        Unit::Datagram { d, from, now, rnd } => {
            &&& i == old.hist.len() + 1 && new.hist[i - 1] == (Ev::Recv { now, from, bytes: d })
            &&& new.slots == old.slots && new.hist.len() == i + 1
            &&& new.hist[i] matches Ev::Sent { to, bytes, .. } && to == from && match shell_route(old, d, from) {
                SpecRoute::VersionNegotiation(v) => bytes == v,
                SpecRoute::NewInitial => (!old.stop && token_of(old, d, from, now) is NotOurs && retry_sent(
                    old,
                    d,
                    from,
                    now,
                    rnd,
                    new,
                )) || refused_by(old, d, from, now, bytes),
                SpecRoute::Drop => rfc_reset_answer(old.cfg.reset_key, d, rnd.tls) == Some(bytes) && unissued(
                    old,
                    rfc_reset_dcid(d)->Some_0,
                ),
                _ => false,
            }
        },
        _ => false,
    }
}

/// Event `i` of `h` is a datagram some unit of the run sent (`sent_by`).
pub open spec fn sent_in(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> bool {
    h[i] is Sent ==> exists|k: int|
        0 <= k < units.len() && (#[trigger] run[k + 1]).hist == h.take(run[k + 1].hist.len() as int) && run[k].hist.len() <= i
            < run[k + 1].hist.len() && sent_by(run[k], units[k], run[k + 1], i)
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// A datagram that opens a connection is not refused by a server with room.
proof fn lemma_opened(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        shell_route(old, d, from) is NewInitial,
        opens_first(d),
        has_room(old),
        !(token_of(old, d, from, now) is Stale),
    ensures
        accepted(old, d, from, now, rnd, new) || retry_sent(old, d, from, now, rnd, new),
{
    if accept_refused(old, d, from, now, rnd) {
        reveal(accepted_ok);
        assert(false);
    }
}

/// A datagram delivered to its connection.
pub(crate) proof fn lemma_drops_known(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        route_spec(old.route, d) == SpecRoute::Existing(c),
    ensures
        old.slots.contains_key(c) ==> drops_known(old, c, d, from, now, new),
{
    if old.slots.contains_key(c) && !shut_out(old.slots[c], from) {
        let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        quictls::api_spec::qs_drops::lemma_receive_drops(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    }
}

/// `lemma_dispatch_adds` for a datagram that names no connection: at most the reset (`unmatched_ok`).
#[verifier::spinoff_prover]
proof fn lemma_unmatched_adds(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        shell_route(old, d, from) is Drop,
        unmatched_ok(old, d, from, now, rnd, new),
    ensures
        old.hist.len() < new.hist.len() <= old.hist.len() + 2,
        new.hist.len() == old.hist.len() + 2 ==> new.hist.last() is Sent && sent_by(
            old,
            Unit::Datagram { d, from, now, rnd },
            new,
            old.hist.len() + 1int,
        ),
{
    hide(rfc_reset_answer);
    hide(unissued);
    hide(units_frame);
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    let n = old.hist.len() as int;
    if rfc_reset_answer(old.cfg.reset_key, d, rnd.tls) is Some {
        assert(new.hist.take(n + 1)[n] == recv[n]);
        assert(new.hist[n] == recv[n]);
    }
}

/// The datagram unit's events: the datagram, taken up (`took`), then at most the one answer (`sent_by`).
#[verifier::spinoff_prover]
pub proof fn lemma_dispatch_adds(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        old.hist.len() < new.hist.len() <= old.hist.len() + 2,
        new.hist.take(old.hist.len() as int) == old.hist,
        new.hist[old.hist.len() as int] == (Ev::Recv { now, from, bytes: d }),
        took(old, Unit::Datagram { d, from, now, rnd }, new, d, from, now),
        new.hist.len() == old.hist.len() + 2 ==> new.hist.last() is Sent && sent_by(
            old,
            Unit::Datagram { d, from, now, rnd },
            new,
            old.hist.len() + 1int,
        ),
{
    hide(unmatched_ok);
    reveal(refused_close);
    reveal(refused_by);
    let n = old.hist.len() as int;
    crate::compose::lemma_dispatch_moves(old, d, from, now, rnd, new);
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    assert(new.hist.take(n + 1)[n] == recv[n]);
    assert(new.hist[n] == recv[n]);
    if shell_route(old, d, from) is Drop {
        lemma_unmatched_adds(old, d, from, now, rnd, new);
        assert(took(old, Unit::Datagram { d, from, now, rnd }, new, d, from, now));
        return;
    }
    if let SpecRoute::Existing(c) = shell_route(old, d, from) {
        lemma_drops_known(old, c, d, from, now, rnd, new);
    }
    if shell_route(old, d, from) is NewInitial && opens_first(d) && has_room(old) && !(token_of(old, d, from, now) is Stale) {
        lemma_opened(old, d, from, now, rnd, new);
    }
}

/// A transmit unit's events: datagrams of its connection, each with its cause.
pub proof fn lemma_transmit_adds(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        old.hist.len() <= new.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
        forall|i: int|
            old.hist.len() <= i < new.hist.len() ==> #[trigger] new.hist[i] is Sent && sent_by(
                old,
                Unit::Transmit { slot, now },
                new,
                i,
            ),
{
    let n = old.hist.len() as int;
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>|
        #[trigger] sends_chain(old, slot, now, new, chain, paths);
    assert forall|i: int| n <= i < new.hist.len() implies #[trigger] new.hist[i] is Sent && sent_by(
        old,
        Unit::Transmit { slot, now },
        new,
        i,
    ) by {
        assert(sent_at(new.hist, n, old.slots[slot], now, paths, chain, i - n));
        assert(new.hist[n + (i - n)] is Sent);
        assert(sent_on(old, slot, now, new, i));
        assert(sent_by(old, Unit::Transmit { slot, now }, new, i));
    }
}

/// The units that say nothing on the wire leave the history as it is.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_unit(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_step(old, u, new),
        u is Timer || u is Pump || u is Slot || u is Part || u is Deferred,
    ensures
        new.hist == old.hist,
{
    hide(units_frame);
}

/// An observation is no datagram, and a dropped datagram has its reason.
#[verifier::spinoff_prover]
proof fn lemma_one_adds(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_step(old, u, new),
        u is Observe || u is Dropped,
    ensures
        old.hist.len() <= new.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
        forall|i: int|
            old.hist.len() <= i < new.hist.len() ==> (#[trigger] new.hist[i] matches Ev::Recv { now, from, bytes } ==> i
                == old.hist.len() && took(old, u, new, bytes, from, now)),
        forall|i: int| old.hist.len() <= i < new.hist.len() && #[trigger] new.hist[i] is Sent ==> sent_by(old, u, new, i),
{
    let n = old.hist.len() as int;
    assert(new.hist.take(n) =~= old.hist);
}

/// What a unit adds to the history: nothing taken away; a datagram received is taken up, and is the first event it adds; one sent has
/// its cause.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_adds(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_step(old, u, new),
    ensures
        old.hist.len() <= new.hist.len(),
        new.hist.take(old.hist.len() as int) == old.hist,
        forall|i: int|
            old.hist.len() <= i < new.hist.len() ==> (#[trigger] new.hist[i] matches Ev::Recv { now, from, bytes } ==> i
                == old.hist.len() && took(old, u, new, bytes, from, now)),
        forall|i: int| old.hist.len() <= i < new.hist.len() && #[trigger] new.hist[i] is Sent ==> sent_by(old, u, new, i),
{
    hide(dispatch_ok);
    let n = old.hist.len() as int;
    assert(old.hist.take(n) =~= old.hist);
    match u {
        Unit::Told { d, .. } => {
            assert(new.hist == old.hist);
        },
        Unit::Datagram { d, from, now, rnd } => lemma_dispatch_adds(old, d, from, now, rnd, new),
        Unit::Observe { .. } | Unit::Dropped { .. } => lemma_one_adds(old, u, new),
        Unit::Transmit { slot, now } => lemma_transmit_adds(old, slot, now, new),
        _ => lemma_quiet_unit(old, u, new),
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Every view's history is a prefix of the last one's.
pub proof fn lemma_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        run[k].hist.len() <= h.len(),
        run[k].hist == h.take(run[k].hist.len() as int),
    decreases run.len() - k,
{
    if k == run.len() - 1 {
        assert(h.take(h.len() as int) =~= h);
    } else {
        lemma_prefix(h, cfg, run, units, k + 1);
        assert(unit_ok(run[k], units[k], run[k + 1]));
        lemma_unit_adds(run[k], units[k], run[k + 1]);
        let n = run[k].hist.len() as int;
        assert(h.take(run[k + 1].hist.len() as int).take(n) =~= h.take(n));
    }
}

/// The unit that added event `i`: the first view to hold it is at or before `m`.
proof fn lemma_adder(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, m: int) -> (k: int)
    requires
        run_ok(h, cfg, run, units),
        1 <= i < run[m].hist.len(),
        0 <= m < run.len(),
    ensures
        0 <= k < units.len(),
        run[k].hist.len() <= i < run[k + 1].hist.len(),
    decreases m,
{
    if i < run[m - 1].hist.len() && m > 0 {
        lemma_adder(h, cfg, run, units, i, m - 1)
    } else {
        m - 1
    }
}

/// The unit that added event `i` (`lemma_adder`), and what it did.
pub proof fn lemma_added(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> (k: int)
    requires
        run_ok(h, cfg, run, units),
        1 <= i < h.len(),
    ensures
        0 <= k < units.len(),
        run[k].hist.len() <= i < run[k + 1].hist.len(),
        run[k].hist == h.take(run[k].hist.len() as int),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist[i] == h[i],
        h[i] matches Ev::Recv { now, from, bytes } ==> i == run[k].hist.len() && took(run[k], units[k], run[k + 1], bytes, from, now),
        h[i] is Sent ==> sent_by(run[k], units[k], run[k + 1], i),
{
    let k = lemma_adder(h, cfg, run, units, i, run.len() - 1);
    lemma_prefix(h, cfg, run, units, k);
    lemma_prefix(h, cfg, run, units, k + 1);
    assert(unit_ok(run[k], units[k], run[k + 1]));
    lemma_unit_adds(run[k], units[k], run[k + 1]);
    assert(h.take(run[k + 1].hist.len() as int)[i] == h[i]);
    k
}

/// E4, MC-4 and B11 over the run: every datagram in the history was taken up or has a stated reason, and every one sent has its cause.
proof fn lemma_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        forall|i: int| 0 <= i < h.len() ==> #[trigger] taken(h, run, units, i),
        forall|i: int| 0 <= i < h.len() ==> #[trigger] sent_in(h, run, units, i),
{
    lemma_prefix(h, cfg, run, units, 0);
    assert(h[0] == h.take(1)[0]);
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] taken(h, run, units, i) by {
        if i > 0 && h[i] is Recv {
            let k = lemma_added(h, cfg, run, units, i);
            assert(run[k].hist == h.take(i));
        }
    }
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] sent_in(h, run, units, i) by {
        if i > 0 && h[i] is Sent {
            let k = lemma_added(h, cfg, run, units, i);
            assert(run[k + 1].hist == h.take(run[k + 1].hist.len() as int));
        }
    }
}

/// The server's history has a run (`server_ok`) in which every datagram received was taken up, or has a stated reason that it was
/// not (`taken`), every one sent has its cause (`sent_in`), and every connection that ended in silence its ground (`ends_ok`). At
/// every view a connection's addresses are those of its paths (`slots_on_paths`), and an open one takes no path for a datagram that opened
/// nothing (`conn_frames_judged`; quic's `critic::lemma_unopened_path_rejects`).
pub open spec fn datagrams_ok(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    exists|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] server_ok_run(h, cfg, run, units) && {
        &&& forall|i: int| 0 <= i < h.len() ==> #[trigger] taken(h, run, units, i)
        &&& forall|i: int| 0 <= i < h.len() ==> #[trigger] sent_in(h, run, units, i)
        &&& ends_ok(run, units)
        &&& forall|k: int| 0 <= k < run.len() ==> slots_on_paths(#[trigger] run[k])
    }
}

pub proof fn lemma_datagrams(h: Seq<Ev>, cfg: SpecConfig)
    requires
        server_ok(h, cfg),
    ensures
        datagrams_ok(h, cfg),
{
    reveal_server_ok(h, cfg);
    let (run, units) = choose|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] server_ok_run(h, cfg, run, units);
    lemma_taken(h, cfg, run, units);
    lemma_ends(h, cfg, run, units);
    assert forall|k: int| 0 <= k < run.len() implies slots_on_paths(#[trigger] run[k]) by {
        lemma_slots_on_paths(h, cfg, run, units, k);
    }
}

} // verus!
