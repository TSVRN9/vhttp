//! The specs of the step that tells connection `j` of a Stateless Reset whose first bytes name connection `b` (RFC 9000 §10.3.1; row
//! reset-token-addr). The run says both ways that a `Told` goes with the datagram that left it due:
//! `all_follow` and `all_told` (docs/design/told-token.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use quic::api_spec::conn_api::route_spec;
use quic::datagram::PathId;
use quic::h3_server_api::h3s_held_ok;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api::{accept_kept, key_carried, qs_inv, qs_reset_step};
use quic::api::conn::conn_inv;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use crate::heard::kept;

use crate::compose::{ran, ran_part};
use crate::exact::reset_now;
use crate::fair::{Src, Turn};
use crate::theorem::{conn_open, holds_addr, token_owner, reset_on_path, sent_at, sent_ok, sends_chain, slot_step, unit_ok, unit_step, units_frame, Addr, SpecServer, SpecSlot, Unit};

verus! {


/// The token that `d` ends in counts for slot `s` on the path that has `from` (RFC 9000 §10.3.1: the tokens of the IDs sent with on it).
pub open spec fn counts_token(s: SpecSlot, d: Seq<u8>, from: Addr) -> bool {
    exists|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from
        && s.q.v_conn_spec().v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), p)
}

/// Who a datagram from `from` is to tell, and behind whom: its first bytes name `b`, and it ends in the token of an open `j` that knows `from`
/// and takes it there.
pub open spec fn told_pair(s: SpecServer, d: Seq<u8>, from: Addr) -> Option<(ConnId, ConnId)> {
    match (route_spec(s.route, d), token_owner(s, d, from)) {
        (SpecRoute::Existing(b), Some(j)) if d.len() >= 21 && b != j && s.slots.contains_key(b) && s.slots.contains_key(j) && holds_addr(s.slots[j], from)
            && conn_open(s.slots[j].q) && counts_token(s.slots[j], d, from) => Some((b, j)),
        _ => None,
    }
}

/// The log gained a packet that the connection's life has as an act: one opened, or one refused (a refusal for a key update
/// that came too early is none, `heard::kept`).
pub open spec fn entry_new(a: Seq<quictls::glue::TlsCall>, b: Seq<quictls::glue::TlsCall>) -> bool {
    exists|i: int| a.len() <= i < b.len() && (#[trigger] b[i] is Got || b[i] is Bad) && kept(b[i])
}

/// `b` took no packet of the datagram (`entry_new`), and the datagram did not make it drain (RFC 9000 §10.3.1 lets the check
/// be skipped where a packet was processed). A close of `b`'s own that no packet caused hides nothing from the others, and
/// neither does a key update that came too early: the packet that shows it authenticates and is
/// refused, its number not counted (RFC 9001 §6), so it was not successfully processed.
pub open spec fn took_none(before: SpecQuicServer, after: SpecQuicServer) -> bool {
    &&& !entry_new(before.log, after.log)
    &&& after.v_conn_spec().v_phase_spec() is Draining ==> before.v_conn_spec().v_phase_spec() is Draining
}

/// The connection that is told after `b`'s unit, `before` it and `after` it.
pub open spec fn left_due(before: SpecServer, d: Seq<u8>, from: Addr, after: SpecServer) -> Option<ConnId> {
    match told_pair(before, d, from) {
        // ... and `b` holds no datagram for later: one it took nothing of may be kept and opened from its backlog (D13's stash). A `b` with no
        // path for the datagram never read it (`theorem::shut_out`), so what it holds is another.
        Some((b, j)) if after.slots.contains_key(b) && took_none(before.slots[b].q, after.slots[b].q)
            && (after.slots[b].q.stash is None || crate::theorem::shut_out(before.slots[b], from))
            // ... and `j` has no stream event that waits to be heard: one told to drain then has nothing for HTTP/3 (§10.2.2)
            && before.slots.contains_key(j) && before.slots[j].q.h3s.conn.v_events_spec().len() == 0 => Some(j),
        _ => None,
    }
}

/// The same where the glue left `b` as it leaves each connection it gave a datagram (`quictls::told_marks` reads the marks of such a
/// one). It always does; `all_told` asks for the `Told` without this, which the run says of no view after a unit.
pub open spec fn tell_due(before: SpecServer, d: Seq<u8>, from: Addr, after: SpecServer) -> Option<ConnId> {
    let b = told_pair(before, d, from)->Some_0.0;
    if left_due(before, d, from, after) is Some && qs_inv(after.slots[b].q) && conn_inv(after.slots[b].q.v_conn_spec()) {
        left_due(before, d, from, after)
    } else {
        None
    }
}

/// The step of `j`: the candidate's, on its path with that address (`dispatch_ok`'s `Reset` arm), with no receipt of its own.
pub open spec fn told_step(old: SpecServer, j: ConnId, d: Seq<u8>, from: Addr, now: u64, new: SpecServer) -> bool {
    let tail = d.subrange(d.len() - 16, d.len() as int);
    &&& d.len() >= 21
    &&& old.slots.contains_key(j) && new.slots.contains_key(j)
    &&& units_frame(old, new, Some(j)) && new.hist == old.hist && new.route == old.route
    &&& new.slots[j].addrs == old.slots[j].addrs && new.slots[j].started == old.slots[j].started
    &&& exists|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[j].q, tail, now, new.slots[j].q, ev)
        && h3s_held_ok(new.slots[j].q.h3s) && accept_kept(old.slots[j].q, new.slots[j].q) && key_carried(old.slots[j].q, new.slots[j].q)
        && reset_on_path(old.slots[j], from, tail, now, new.slots[j].q, ev)
    // the token was one of an ID it sent with on that path, so an open connection drains with no close of its own (RFC 9000 §10.3.1)
    &&& old.slots[j].q.v_conn_spec().v_phase_spec() is Open ==> quictls::resets::quiet(new.slots[j].q.h3s.conn)
        && !quictls::resets::peer_closed(old.slots[j].q.h3s.conn, new.slots[j].q.h3s.conn)
}

/// A connection that sends nothing more: draining, or closed (RFC 9000 §10.2.2).
pub open spec fn silent(q: SpecQuicServer) -> bool {
    q.v_conn_spec().v_phase_spec() is Draining || q.v_conn_spec().v_phase_spec() is Closed
}

/// No call of the shell's own takes such a connection out of it.
pub proof fn lemma_shell_keeps_silent(a: SpecQuicServer, b: SpecQuicServer)
    requires
        crate::theorem::shell_moved(a, b),
        silent(a),
    ensures
        silent(b),
{
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out) {
        assert(silent(b));
    } else if quictls::api::qs_retire_step(a, b) {
        assert(silent(b));
    } else if quictls::api::qs_count_step(a, b) {
        assert(silent(b));
    } else {
        assert(silent(b));
    }
}

/// So it stays over the shell's own calls on it (a unit's tail).
pub proof fn lemma_tail_keeps_silent(c: ConnId, vs: Seq<SpecServer>)
    requires
        crate::compose::slot_tail(c, vs),
        vs[0].slots.contains_key(c) && silent(vs[0].slots[c].q),
        vs.last().slots.contains_key(c),
    ensures
        silent(vs.last().slots[c].q),
    decreases vs.len(),
{
    if vs.len() > 1 {
        let ws = vs.drop_last();
        let n = vs.len() - 1;
        assert(unit_ok(vs[n - 1], Unit::Slot { c }, vs[n - 1 + 1]));
        assert(unit_step(vs[n - 1], Unit::Slot { c }, vs[n]));
        assert(slot_step(vs[n - 1], c, vs[n]));
        assert forall|i: int| 0 <= i < ws.len() - 1 implies #[trigger] unit_ok(ws[i], Unit::Slot { c }, ws[i + 1]) by {
            assert(unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]));
        }
        // a slot is not made again by the shell's calls
        lemma_tail_had(c, vs, n - 1);
        lemma_tail_keeps_silent(c, ws);
        lemma_shell_keeps_silent(vs[n - 1].slots[c].q, vs[n].slots[c].q);
    }
}

proof fn lemma_tail_had(c: ConnId, vs: Seq<SpecServer>, k: int)
    requires
        crate::compose::slot_tail(c, vs),
        0 <= k < vs.len(),
    ensures
        vs[k].slots.contains_key(c) || k == vs.len() - 1,
{
    if k < vs.len() - 1 {
        assert(unit_ok(vs[k], Unit::Slot { c }, vs[k + 1]));
        assert(unit_step(vs[k], Unit::Slot { c }, vs[k + 1]));
    }
}

/// Unit `i` is the datagram unit that the `Told` at `k` follows, and the `Told` reset its connection (RFC 9000 §10.3.1).
pub open spec fn told_follows_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int) -> bool {
    units[k] matches Unit::Told { c, d, from, now } && units[i] is Datagram && units[i]->Datagram_d == d && units[i]->Datagram_from == from
        && units[i]->Datagram_now == now && tell_due(run[i], d, from, run[i + 1]) == Some(c) && (forall|m: int| i < m < k ==> #[trigger] units[m] is Slot) && run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c)
        && reset_now(Some(run[k].slots[c].q), run[k + 1].slots[c].q, d)
}

/// Unit `i`, if it is a datagram's and leaves a connection due, has that connection's `Told` after it.
pub open spec fn told_for(run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> bool {
    units[i] matches Unit::Datagram { d, from, now, .. } ==> (left_due(run[i], d, from, run[i + 1]) is Some ==> exists|k: int|
        i < k < units.len() && #[trigger] told_follows_at(run, units, k, i))
}

/// Every connection that a datagram left due was told of it.
#[verifier::opaque]
pub open spec fn all_told(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < units.len() ==> #[trigger] told_for(run, units, i)
}

/// A server that has taken no unit has nobody to tell.
pub proof fn lemma_told_none(run: Seq<SpecServer>)
    ensures
        all_told(run, Seq::empty()),
{
    reveal(all_told);
}

/// A `Told` stays behind its datagram with more units after it.
pub proof fn lemma_follows_at_kept(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, k: int, i: int)
    requires
        0 <= i < k < units.len(),
        run.len() == units.len() + 1,
        run.len() <= run2.len(),
        units.len() <= units2.len(),
        run2.take(run.len() as int) == run,
        units2.take(units.len() as int) == units,
        told_follows_at(run, units, k, i),
    ensures
        told_follows_at(run2, units2, k, i),
{
    assert forall|m: int| i <= m <= k implies #[trigger] units2[m] == units[m] by {
        assert(units2[m] == units2.take(units.len() as int)[m]);
    }
    assert(run2[i] == run2.take(run.len() as int)[i] && run2[i + 1] == run2.take(run.len() as int)[i + 1]);
    assert(run2[k] == run2.take(run.len() as int)[k] && run2[k + 1] == run2.take(run.len() as int)[k + 1]);
    assert forall|m: int| i < m < k implies #[trigger] units2[m] is Slot by {
        assert(units2[m] == units[m]);
    }
}

/// Unit `i` keeps what it says with more units after it.
proof fn lemma_told_for_kept(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, i: int)
    requires
        0 <= i < units.len(),
        run.len() == units.len() + 1,
        run.len() <= run2.len(),
        units.len() <= units2.len(),
        run2.take(run.len() as int) == run,
        units2.take(units.len() as int) == units,
        told_for(run, units, i),
    ensures
        told_for(run2, units2, i),
{
    assert(units2[i] == units2.take(units.len() as int)[i]);
    assert(run2[i] == run2.take(run.len() as int)[i] && run2[i + 1] == run2.take(run.len() as int)[i + 1]);
    if let Unit::Datagram { d, from, .. } = units[i] {
        if left_due(run[i], d, from, run[i + 1]) is Some {
            let k = choose|k: int| i < k < units.len() && #[trigger] told_follows_at(run, units, k, i);
            lemma_follows_at_kept(run, units, run2, units2, k, i);
        }
    }
}

/// More units, none of them a datagram's, leave nobody untold.
pub proof fn lemma_told_more(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        run.len() <= run2.len(),
        units.len() <= units2.len(),
        run2.take(run.len() as int) == run,
        units2.take(units.len() as int) == units,
        forall|i: int| units.len() <= i < units2.len() ==> !(#[trigger] units2[i] is Datagram),
        all_told(run, units),
    ensures
        all_told(run2, units2),
{
    reveal(all_told);
    assert forall|i: int| 0 <= i < units2.len() implies #[trigger] told_for(run2, units2, i) by {
        if i < units.len() {
            assert(told_for(run, units, i));
            lemma_told_for_kept(run, units, run2, units2, i);
        }
    }
}

/// Nor do a turn's units, if its source is no datagram.
pub proof fn lemma_told_ran(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, t: Option<Turn>)
    requires
        ran(run, units, run2, units2, t),
        t matches Some(t) ==> !(t.src is Datagram),
        all_told(run, units),
    ensures
        all_told(run2, units2),
{
    reveal(ran);
    reveal(ran_part);
    assert forall|i: int| units.len() <= i < units2.len() implies !(#[trigger] units2[i] is Datagram) by {
        assert(crate::compose::is_work(units2[i]) ==> (t matches Some(t) && crate::compose::works_as(run2[i], units2[i], run2[i + 1], t)));
    }
    lemma_told_more(run, units, run2, units2);
}

/// So do a datagram's unit that leaves a connection due only if its `Told` comes after it, and others.
pub proof fn lemma_told_datagram(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        run.len() < run2.len(),
        units.len() < units2.len(),
        run2.take(run.len() as int) == run,
        units2.take(units.len() as int) == units,
        forall|i: int| units.len() < i < units2.len() ==> !(#[trigger] units2[i] is Datagram),
        told_for(run2, units2, units.len() as int),
        all_told(run, units),
    ensures
        all_told(run2, units2),
{
    reveal(all_told);
    assert forall|i: int| 0 <= i < units2.len() implies #[trigger] told_for(run2, units2, i) by {
        if i < units.len() {
            assert(told_for(run, units, i));
            lemma_told_for_kept(run, units, run2, units2, i);
        }
    }
}

/// The `Told` at `k` of a run follows the unit of its datagram, with the shell's own calls on slots between them, and that unit left it due.
#[verifier::opaque]
pub open spec fn told_follows(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    exists|i: int| 0 <= i < k && #[trigger] told_follows_at(run, units, k, i)
}

/// Every `Told` of a run follows its datagram.
pub open spec fn all_follow(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int| 0 <= k < units.len() && #[trigger] units[k] is Told ==> told_follows(run, units, k)
}

/// So it does with one unit more.
pub proof fn lemma_follows_push(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        all_follow(run, units),
        u is Told ==> told_follows(run.push(new), units.push(u), units.len() as int),
    ensures
        all_follow(run.push(new), units.push(u)),
{
    let (run2, units2) = (run.push(new), units.push(u));
    assert forall|k: int| 0 <= k < units2.len() && #[trigger] units2[k] is Told implies told_follows(run2, units2, k) by {
        if k < units.len() {
            assert(units2[k] == units[k]);
            lemma_follows_kept(run, units, run2, units2, k);
        }
    }
}

/// So it does of the first `n` units.
pub proof fn lemma_follows_take(run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        run.len() == units.len() + 1,
        0 <= n <= units.len(),
        all_follow(run, units),
    ensures
        all_follow(run.take(n + 1), units.take(n)),
{
    let (run2, units2) = (run.take(n + 1), units.take(n));
    assert forall|k: int| 0 <= k < units2.len() && #[trigger] units2[k] is Told implies told_follows(run2, units2, k) by {
        assert(units2[k] == units[k]);
        lemma_follows_kept(run2, units2, run, units, k);
    }
}

/// What it says of the `Told` at `k` is said of the units up to `k` alone.
proof fn lemma_follows_kept(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, k: int)
    requires
        0 <= k < units.len(),
        k < units2.len(),
        k + 1 < run.len(),
        k + 1 < run2.len(),
        forall|i: int| 0 <= i <= k ==> #[trigger] units[i] == units2[i],
        forall|i: int| 0 <= i <= k + 1 ==> #[trigger] run[i] == run2[i],
        units[k] is Told,
    ensures
        told_follows(run, units, k) == told_follows(run2, units2, k),
{
    reveal(told_follows);
    assert(units[k] == units2[k]);
    assert forall|i: int| 0 <= i < k && told_follows_at(run, units, k, i) implies told_follows_at(run2, units2, k, i) by {
        assert(units[i] == units2[i] && run[i] == run2[i] && run[i + 1] == run2[i + 1] && run[k] == run2[k] && run[k + 1] == run2[k + 1]);
        assert forall|m: int| i < m < k implies #[trigger] units2[m] is Slot by {
            assert(units[m] == units2[m]);
        }
    }
    assert forall|i: int| 0 <= i < k && told_follows_at(run2, units2, k, i) implies told_follows_at(run, units, k, i) by {
        assert(units[i] == units2[i] && run[i] == run2[i] && run[i + 1] == run2[i + 1] && run[k] == run2[k] && run[k + 1] == run2[k + 1]);
        assert forall|m: int| i < m < k implies #[trigger] units[m] is Slot by {
            assert(units[m] == units2[m]);
        }
    }
}

} // verus!
