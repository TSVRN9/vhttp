//! The client's Stateless Reset to the connection that the datagram's first bytes name (RFC 9000 §10.3.1): it names no other connection there
//! (`names_no_other`). Whatever the connection's keys make of its packets: where the server processes none, the token at its end drains the connection,
//! by `receive` where the table still leads the ID there, by the token's route where it does not, and also where a packet in error had closed it
//! first. `reset_out.rs` has the datagram that names no connection. docs/areas/cl-recv.md.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::woven::whole;
use crate::moved_over::over_moved;

use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::excused_run::*;
use crate::heard::*;
use crate::heard_step::act_of;
use crate::heard_out::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::received::lemma_lives_then;
use crate::reset_out::*;
use crate::path_link::{lemma_slot_paths, slot_path};
use crate::slot_paths::addrs_apart;
use crate::taken::lemma_added;
use crate::theorem::*;
use crate::token_table::*;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::opened::{packet_at, unprotected_at};
use crate::heard_fold::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use quictls::api_spec::qs_acts::{done_at, gone, was_got};
use quic::payload::PacketKind;
use quic::route::{find_key, ConnId, SpecRoute};
use crate::told_token::{counts_token, entry_new, left_due, tell_due, told_follows_at, told_pair, took_none};
use quictls::api_spec::qs_acts::{key_is, largest_got};
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_view::SpecRand;
use crate::why_run::first_rx;
use crate::named::later;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quictls::api_spec::qs_opens::{errless_at, opens_ready, shut_at, took_app};
use quictls::api_spec::qs_rest::{all_in, app_got};
use crate::met_run;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// ---- the statement -------------------------------------------------------------------------------------------------------

/// The first bytes of `h[at]` name no connection there but life `j`.
#[verifier::opaque]
pub open spec fn names_no_other(h: Seq<Ev>, ls: Seq<Life>, at: int, j: int) -> bool {
    dcid_of(ev_data(h[at])) matches Some(x) ==> forall|i: int| #![trigger ls[i]] alive(h, ls, at).contains(i) && i != j ==> x != ls[i].odcid && !issued_id(
        h, ls[i], x)
}

/// Unit `k` took up a datagram whose first bytes name connection `b`, its token is that of another, `c`, and `b` did not get away with
/// nothing of it: it was made to drain by it, or closed for a packet of it that no act shows, and processed none (RFC 9000 §10.3.1 lets
/// the check be skipped where one was processed; docs/design/told-token.md). A datagram that no connection is to take for a reset is not one.
pub open spec fn left_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    let (d, from, s, t) = (units[k]->Datagram_d, units[k]->Datagram_from, run[k], run[k + 1]);
    route_spec(s.route, d) matches SpecRoute::Existing(b) && token_owner(s, d, from) matches Some(c) && c != b && !(took_none(s.slots[b].q, t.slots[b].q)
        || entry_new(s.slots[b].q.log, t.slots[b].q.log) || drained_unfed(s.slots[b].q, t.slots[b].q))
}

/// The connection began to drain and processed no packet: by a reset token it looked for (`lemma_drained_takes`).
pub open spec fn drained_unfed(a: quictls::api_spec::qs_view::SpecQuicServer, b: quictls::api_spec::qs_view::SpecQuicServer) -> bool {
    &&& !(a.h3s.conn.v_phase_spec() is Draining)
    &&& b.h3s.conn.v_phase_spec() is Draining
    &&& b.h3s.conn.rx_log.len() <= a.h3s.conn.rx_log.len()
}

/// Entry `i` is one the step added, a packet's, that the life keeps (`entry_new`'s witness, closed where it is only handed on).
#[verifier::opaque]
spec fn entry_at(a: Seq<quictls::glue::TlsCall>, b: Seq<quictls::glue::TlsCall>, i: int) -> bool {
    &&& a.len() <= i < b.len()
    &&& b[i] is Got || b[i] is Bad
    &&& kept(b[i])
}

/// The unit's datagram, which names connection `b`, and whose token is another's: `b` took nothing of it.
pub open spec fn behind_quiet(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    let (d, s, t) = (units[k]->Datagram_d, run[k], run[k + 1]);
    route_spec(s.route, d) matches SpecRoute::Existing(b) && took_none(s.slots[b].q,
        t.slots[b].q)
}

/// An entry the log keeps is one of its acts.
proof fn lemma_entry_listed(log: Seq<quictls::glue::TlsCall>, n: int, k: int, at: int, r: int, m: nat, i: int) -> (j: int)
    requires
        0 <= n <= i < k <= log.len(),
        kept(log[i]),
    ensures
        0 <= j < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[j] == act_of(log[i], at, r, seen_acts(log, n, log[i], m)),
    decreases k,
{
    reveal_with_fuel(log_acts, 2);
    if i == k - 1 {
        log_acts(log, n, k - 1, at, r, m).len() as int
    } else {
        lemma_entry_listed(log, n, k - 1, at, r, m, i)
    }
}

/// A packet's entry that the step added is an act of the life after it, of the datagram.
#[verifier::spinoff_prover]
proof fn lemma_entry_in(l: Life, m: Life, p: Seq<quictls::glue::TlsCall>, q: Seq<quictls::glue::TlsCall>, at: int, r: int, i: int)
    requires
        (l.acts + heard_more(l, p, q, at, r)).is_prefix_of(m.acts),
        entry_at(p, q, i),
    ensures
        answered_in_life(m, at),
{
    reveal(entry_at);
    let x = lemma_entry_listed(q, p.len() as int, q.len() as int, at, r, l.acts.len(), i);
    let e = l.acts.len() + x;
    let xs = heard_more(l, p, q, at, r);
    assert((l.acts + xs)[e] == xs[x]);
    assert(m.acts[e] == act_of(q[i], at, r, seen_acts(q, p.len() as int, q[i], l.acts.len())));
}

/// Life `z` opened or refused a packet of `h[at]`.
spec fn answered_in_life(z: Life, at: int) -> bool {
    exists|e: int| 0 <= e < z.acts.len() && (((#[trigger] z.acts[e]) matches Act::Opened { at: n, .. } && n == at) || (z.acts[e] matches Act::Refused { at: n, .. }
        && n == at))
}

/// Some life of the run's first `k` units opened or refused a packet of `h[at]`.
#[verifier::opaque]
spec fn answered_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int) -> bool {
    exists|j: int| 0 <= j < led_of(run, units, k).0.ls.len() && answered_in_life(#[trigger] led_of(run, units, k).0.ls[j], at)
}

/// ... so some life of the run did.
#[verifier::spinoff_prover]
proof fn lemma_answered_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_kept(run, units, ls),
        0 <= k <= units.len(),
        answered_at(run, units, k, at),
    ensures
        opened_by_one(ls, at),
{
    hide(server_ok_run);
    hide(led_of);
    reveal(answered_at);
    reveal(lives_kept);
    let j = choose|j: int| 0 <= j < led_of(run, units, k).0.ls.len() && answered_in_life(#[trigger] led_of(run, units, k).0.ls[j], at);
    let m = led_of(run, units, k).0.ls[j];
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    let e = choose|e: int| 0 <= e < m.acts.len() && (((#[trigger] m.acts[e]) matches Act::Opened { at: n, .. } && n == at) || (m.acts[e] matches Act::Refused { at: n, .. }
        && n == at));
    assert(ls[j].acts.take(m.acts.len() as int)[e] == ls[j].acts[e]);
    assert(ls[j].acts[e] == m.acts[e]);
}

/// The entry is an act of the life after the unit.
#[verifier::spinoff_prover]
proof fn lemma_entry_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, at: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        entry_at(run[k].slots[c].q.log, run[k + 1].slots[c].q.log, i),
    ensures
        j < led_of(run, units, k + 1).0.ls.len(),
        answered_in_life(led_of(run, units, k + 1).0.ls[j], at),
{
    hide(server_ok_run);
    hide(run_ok);
    let (l, m) = (led_of(run, units, k).0.ls[j], led_of(run, units, k + 1).0.ls[j]);
    lemma_own_acts(h, cfg, run, units, k, c, j);
    lemma_entry_in(l, m, run[k].slots[c].q.log, run[k + 1].slots[c].q.log, at, draw_ix(run[k].hist), i);
}

/// `b` took or refused a packet of the datagram: its life has the act (RFC 9000 §10.3.1 lets the check be skipped).
#[verifier::spinoff_prover]
proof fn lemma_behind_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, b: ConnId, i: int, at: int) 
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_kept(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        left_in(run, units, k, b, i),
    ensures
        opened_by_one(ls, at),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(opened_by_one);
    assert({
        &&& route_spec(run[k].route, units[k]->Datagram_d) == SpecRoute::Existing(b)
        &&& run[k].slots.contains_key(b)
        &&& run[k + 1].slots.contains_key(b)
        &&& entry_at(run[k].slots[b].q.log, run[k + 1].slots[b].q.log, i)
    }) by {
        reveal(left_in);
    }
    lemma_behind_given(h, cfg, run, units, k, b, i);
    let j = lemma_behind_life(h, cfg, run, units, k, b);
    lemma_entry_then(h, cfg, run, units, k, b, j, at, i);
    assert(answered_at(run, units, k + 1, at)) by {
        reveal(answered_at);
    }
    lemma_answered_later(h, cfg, run, units, ls, k + 1, at);
}

/// The life of a slot's connection.
#[verifier::spinoff_prover]
proof fn lemma_behind_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId) -> (j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(b),
    ensures
        led_of(run, units, k).0.who.contains_key(b) && led_of(run, units, k).0.who[b] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
{
    hide(server_ok_run);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    let (s, w) = (run[k], led_of(run, units, k).0);
    assert(world_ok(s, w));
    assert(w.who.contains_key(b));
    w.who[b]
}

/// A datagram that left an entry went to an open connection, which took it.
#[verifier::spinoff_prover]
proof fn lemma_behind_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) == SpecRoute::Existing(b),
        run[k].slots.contains_key(b),
        run[k + 1].slots.contains_key(b),
        entry_at(run[k].slots[b].q.log, run[k + 1].slots[b].q.log, i),
    ensures
        met_run::gave_to(run[k], units[k], b),
{
    hide(server_ok_run);
    reveal(entry_at);
    let (s, t, d, from, now, rnd) = (run[k], run[k + 1], units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now,
        units[k]->Datagram_rnd);
    assert(unit_ok(s, units[k], t)) by {
        crate::amps_named::lemma_run_step(h, cfg, run, units, k);
    }
    lemma_shell_existing(s, d, from, b);
    assert(dispatch_ok(s, d, from, now, rnd, t));
    let (p, q) = (s.slots[b].q, t.slots[b].q);
    assert(delivered(s, b, d, from, now, rnd, t) && !shut_out(s.slots[b], from));
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s.slots[b], from, path, t.slots[b]) && #[trigger] receive_step(p, d, path,
        now, rnd, q, ev);
    assert(slots_sound(s)) by {
        lemma_sound_at(h, cfg, run, units, k);
    }
    assert(crate::dropped::slot_sound(p)) by {
        reveal(crate::dropped::slots_sound);
    }
    assert(quictls::api::qs_inv(p) && quic::api::conn::conn_inv(p.v_conn_spec())) by {
        reveal(crate::dropped::slot_sound);
    }
    if !(p.h3s.conn.v_phase_spec() is Open) {
        quictls::told_marks::lemma_receive_ended(p, d, path, now, rnd, q, ev);
        assert(p.log.len() <= i < q.log.len() && (q.log[i] is Got || q.log[i] is Bad));
        assert(false);
    }
}


/// So did the unit that took up `h[at]`.
pub open spec fn told_left(run: Seq<SpecServer>, units: Seq<Unit>, at: int) -> bool {
    exists|k: int| 0 <= k < units.len() && units[k] is Datagram && run[k].hist.len() == at && #[trigger] left_at(run, units, k)
}

/// Life `l`, there when the turn of `h[at]` began and when it came, and not over: if the datagram is a Stateless Reset for it, that ended it, or it
/// takes no datagram from where this one came.
#[verifier::opaque]
pub open spec fn own_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) is Some && !gone_by(l, at) ==> exists|m: int| #[trigger]
        there_by(h, l, at, m) && had_by(l, at, m) && (over_moved(h, cfg, l, y, m, at) || (!takes_from(h, l.acts.take(m), ev_peer(h[at])) && exists|e: int| #[trigger]
        brought(h, l, at, m, e)) || token_not(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at])) || reset_then(l, m, at))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# Endpoints MAY skip this check if any
//# packet from a datagram is successfully processed.
/// Every datagram of the history that names no other life: its life heard it as a Stateless Reset, unless the server processed a packet of it.
#[verifier::opaque]
pub open spec fn all_own_resets_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && names_no_other(h, ls, at, j)
        ==> unlucky_turn(h, ls, at) || given_to_another(h, ls, at, j) || own_heard(h, cfg, ls[j], ms[j], at) || opened_by_one(ls, at)
}

/// And every datagram that names another: its life was told of it, or it is one of those left (`told_left`).
#[verifier::opaque]
pub open spec fn all_behind_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && !told_left(run, units, at)
        ==> unlucky_turn(h, ls, at) || given_to_another(h, ls, at, j) || own_heard(h, cfg, ls[j], ms[j], at) || opened_by_one(ls, at)
}

// ---- the connection ------------------------------------------------------------------------------------------------------

/// An open connection looks for the last 16 bytes of the datagram, and its walk has them in hand.
#[verifier::spinoff_prover]
proof fn lemma_tail_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, to: Addr, now: u64)
    requires
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, d, to),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        slot_path(h, l.acts, s),
        addrs_apart(s.addrs),
    ensures
        quic::api::conn::conn_inv(s.q.h3s.conn),
        d.len() >= 21,
        ({
            let q = s.q;
            let rx = quic::api_spec::p4d_pipe::rx_of_kp(q.h3s.conn, q.keys, q.kp, q.failed_lh, quictls::api_spec::qs_kp::qs_nn(q), d, now).0;
            rx.reset_tail == Some(d.subrange(d.len() - 16, d.len() as int))
        }),
        s.q.h3s.conn.v_reset_matches(d.subrange(d.len() - 16, d.len() as int)),
        held_at(s, d.subrange(d.len() - 16, d.len() as int), to),
{
    let q = s.q;
    assert(d.len() >= 21) by {
        reveal(token_alone);
    }
    assert(quic::api::conn::conn_inv(q.h3s.conn) && crate::dropped::slot_fit(q)) by {
        crate::dropped::lemma_sound_fit(q);
        reveal(slot_sound);
    }
    assert(!quic::api_spec::p4d_pipe::rx_over(q.kp, q.failed_lh)) by {
        reveal(slot_sound);
    }
    lemma_token_held(h, cfg, l, s, d, to);
    assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
    lemma_held_match(q, d.skip(d.len() - 16));
}

/// `receive` of it resets the connection, unless the connection processes a packet of it.
#[verifier::spinoff_prover]
proof fn lemma_receive_own(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, c: ConnId, old: SpecServer, d: Seq<u8>, from: Addr, now: u64,
    rnd: SpecRand, new: SpecServer)
    requires
        slot_path(h, l.acts, s),
        addrs_apart(s.addrs),
        view_known(h, cfg, l, s),
        old.slots.contains_key(c) && old.slots[c] == s,
        slot_sound(s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, d, from),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        delivered(old, c, d, from, now, rnd, new),
    ensures
        new.slots.contains_key(c),
        reset_now(Some(s.q), new.slots[c].q, d) || new.slots[c].q.h3s.conn.rx_log.len() > s.q.h3s.conn.rx_log.len(),
{
    let q = s.q;
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(
        old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert(s.addrs.contains_key(path) && s.addrs[path] == from) by {
        reveal(holds_addr);
        lemma_tail_held(h, cfg, l, s, d, from, now);
    }
    lemma_tail_held(h, cfg, l, s, d, from, now);
    lemma_receive_takes(q, d, path, now, rnd, new.slots[c].q, ev);
}

/// The same of the connection alone.
#[verifier::spinoff_prover]
proof fn lemma_receive_takes(q: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rnd: SpecRand, n: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(q, d, path, now, rnd, n, ev),
        quic::api::conn::conn_inv(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
        d.len() >= 21,
        quic::api_spec::p4d_pipe::rx_of_kp(q.h3s.conn, q.keys, q.kp, q.failed_lh, quictls::api_spec::qs_kp::qs_nn(q), d, now).0.reset_tail == Some(
            d.subrange(d.len() - 16, d.len() as int)),
        q.h3s.conn.v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), path),
    ensures
        reset_now(Some(q), n, d) || n.h3s.conn.rx_log.len() > q.h3s.conn.rx_log.len(),
{
    hide(quic::api_spec::p4d_pipe::rx_of_kp);
    quictls::resets_idle::lemma_receive_idle(q, d, path, now, rnd, n, ev);
}

/// The unit took the datagram up and reset the connection of slot `c`.
#[verifier::opaque]
spec fn unit_reset(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    &&& reset_now(Some(old.slots[c].q), new.slots[c].q, ev_data(new.hist[old.hist.len() as int]))
    &&& new.hist.len() == old.hist.len() + 1 && new.hist.last() is Recv
}

/// The unit gave the datagram to the connection of slot `c`, which processed a packet of it.
#[verifier::opaque]
spec fn unit_processed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    &&& route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c)
    &&& new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len()
}

proof fn lemma_dispatched(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        u is Datagram,
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c) || shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Reset(c),
        holds_addr(old.slots[c], u->Datagram_from),
        !shut_out(old.slots[c], u->Datagram_from),
    ensures
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c) ==> delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now,
            u->Datagram_rnd, new),
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c) ==> new.hist == old.hist.push(
            Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
{
    let (d, from, t, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, t, rnd, new));
}

/// Given by the ID it names: `receive` took it.
#[verifier::spinoff_prover]
proof fn lemma_own_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand,
    new: SpecServer)
    requires
        slot_path(h, l.acts, old.slots[c]),
        addrs_apart(old.slots[c].addrs),
        view_known(h, cfg, l, old.slots[c]),
        old.slots.contains_key(c),
        slot_sound(old.slots[c].q),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, d, from),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        delivered(old, c, d, from, now, rnd, new),
        new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
    ensures
        new.slots.contains_key(c),
        unit_reset(old, new, c) || new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len(),
{
    hide(reset_now);
    reveal(unit_reset);
    lemma_receive_own(h, cfg, l, old.slots[c], c, old, d, from, now, rnd, new);
    assert(ev_data(new.hist[old.hist.len() as int]) == d);
}

/// Given by the token at its end: the unit reset the connection.
#[verifier::spinoff_prover]
proof fn lemma_own_token(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        slot_path(h, l.acts, old.slots[c]),
        addrs_apart(old.slots[c].addrs),
        u is Datagram,
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        view_known(h, cfg, l, old.slots[c]),
        slot_sound(old.slots[c].q),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, u->Datagram_d, u->Datagram_from),
        shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Reset(c),
        holds_addr(old.slots[c], u->Datagram_from),
    ensures
        new.slots.contains_key(c),
        unit_reset(old, new, c),
{
    hide(reset_now);
    reveal(unit_reset);
    let (d, from, t) = (u->Datagram_d, u->Datagram_from, u->Datagram_now);
    lemma_tail_held(h, cfg, l, old.slots[c], d, from, t);
    assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
    lemma_reset_unit(old, u, new, c, t);
}

/// The unit that took it up reset the connection that the ID or the token leads to, or `receive` processed a packet of it.
#[verifier::spinoff_prover]
proof fn lemma_own_unit(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        slot_path(h, l.acts, old.slots[c]),
        addrs_apart(old.slots[c].addrs),
        u is Datagram,
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        view_known(h, cfg, l, old.slots[c]),
        slot_sound(old.slots[c].q),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, u->Datagram_d, u->Datagram_from),
        u->Datagram_d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c) || shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Reset(c),
        holds_addr(old.slots[c], u->Datagram_from),
        !shut_out(old.slots[c], u->Datagram_from),
    ensures
        new.slots.contains_key(c),
        unit_reset(old, new, c) || unit_processed(old, u, new, c),
{
    hide(unit_ok);
    reveal(unit_processed);
    let (d, from, t, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    if route_spec(old.route, d) == SpecRoute::Existing(c) {
        lemma_dispatched(old, u, new, c);
        lemma_own_named(h, cfg, l, old, c, d, from, t, rnd, new);
    } else {
        lemma_own_token(h, cfg, l, old, u, new, c);
    }
}

// ---- the run -------------------------------------------------------------------------------------------------------------

/// The datagram goes to the life: by the ID it names, or by its token; or another life's client gave the token too.
#[verifier::spinoff_prover]
proof fn lemma_own_route(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        at == run[k].hist.len(),
        at < h.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        takes_token(run[k].slots[c], ev_data(h[at]), ev_peer(h[at])),
        ev_data(h[at]).len() >= 21,
    ensures
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c)
            || given_to_another(h, ls, at, j) || !names_no_other(h, ls, at, j) && route_spec(run[k].route, ev_data(h[at])) is Existing && token_owner(run[k],
            ev_data(h[at]), ev_peer(h[at])) == Some(c),
{
    hide(server_ok_run);
    let (s, d) = (run[k], ev_data(h[at]));
    if let Some(x) = dcid_of(d) {
        if let Some(b) = find_key(s.route.cids, x) {
            if names_no_other(h, ls, at, j) {
                lemma_named_route(h, cfg, run, units, ls, k, c, j, at, b, x);
            } else {
                lemma_existing_route(s, d, b);
                if b != c {
                    crate::reset_out::lemma_owner_or_twice(h, cfg, run, units, ls, k, c, j, at);
                }
            }
            return;
        }
    }
    crate::reset_out::lemma_nobody_route(s, d);
    crate::reset_out::lemma_goes_or_twice(h, cfg, run, units, ls, k, c, j, at);
}

/// The table leads the ID that the datagram names to the life's own slot, and so does `shell_route`.
#[verifier::spinoff_prover]
proof fn lemma_named_route(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int, b: ConnId,
    x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        names_no_other(h, ls, at, j),
        dcid_of(ev_data(h[at])) == Some(x),
        find_key(run[k].route.cids, x) == Some(b),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c),
{
    hide(server_ok_run);
    lemma_named_is(h, cfg, run, units, ls, k, b, c, j, at, x);
    lemma_existing_route(run[k], ev_data(h[at]), c);
}

proof fn lemma_existing_route(s: SpecServer, d: Seq<u8>, c: ConnId)
    requires
        dcid_of(d) matches Some(x) && find_key(s.route.cids, x) == Some(c),
    ensures
        route_spec(s.route, d) == SpecRoute::Existing(c),
{
}

/// The table leads the ID that the datagram names to the life's own slot.
#[verifier::spinoff_prover]
proof fn lemma_named_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, b: ConnId, c: ConnId, j: int,
    at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        names_no_other(h, ls, at, j),
        dcid_of(ev_data(h[at])) == Some(x),
        find_key(run[k].route.cids, x) == Some(b),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        b == c,
{
    hide(server_ok_run);
    hide(run_ok);
    crate::answers::lemma_named_slot(h, cfg, run, units, ls, k, b, x);
    let i = led_of(run, units, k).0.who[b];
    assert(i == j) by {
        reveal(names_no_other);
        assert(ls[i] == ls[i]);
    }
    lemma_one_leads(h, cfg, run, units, k, b, c, j, x);
}

/// Two slots named by the table that lead the one life are one.
#[verifier::spinoff_prover]
proof fn lemma_one_leads(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId, c: ConnId, j: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        units[k] is Datagram,
        find_key(run[k].route.cids, x) == Some(b),
        led_of(run, units, k).0.who[b] == j,
    ensures
        b == c,
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    crate::id_table::lemma_ids_tied(h, cfg, run, units, k);
    let (s, w) = (run[k], led_of(run, units, k).0);
    assert(s.slots.contains_key(b)) by {
        reveal(crate::id_table::ids_tied);
        reveal(crate::id_table::ids_led);
    }
    assert(world_ok(s, w));
    assert(w.who.contains_key(b));
}

/// The unit that took it up reset the life.
#[verifier::spinoff_prover]
proof fn lemma_own_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        !(units[k] is Transmit || units[k] is Observe),
        reset_now(Some(run[k].slots[c].q), run[k + 1].slots[c].q, ev_data(run[k + 1].hist[run[k].hist.len() as int])),
        run[k + 1].hist.len() == run[k].hist.len() + 1 && run[k + 1].hist.last() is Recv,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, p) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    lemma_led_step(h, cfg, run, units, k);
    assert(r2 == led_next(old, u, new, p, r));
    lemma_reset_act(old, u, new, p, r, c, j);
    lemma_lives_then(h, cfg, run, units, ls, k + 1, j);
    lemma_then_on(r2.0.ls[j], ls[j], r.0.ls[j].acts.len() as int, old.hist.len() as int);
}

/// What the datagram's turn did to life `j`, which had done the acts `l.acts`: it ended it, or the server opened a packet of it.
#[verifier::opaque]
spec fn turn_took(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, at: int, j: int) -> bool {
    reset_then(ls[j], l.acts.len() as int, at) || opened_by_one(ls, at)
}

/// The connection was open, and the datagram a reset for it: it ended the connection, or the server processed a
/// packet of it.
#[verifier::spinoff_prover]
proof fn lemma_open_own(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        run[k].cfg == cfg,
        at < h.len(),
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
        ev_data(h[at]).len() <= quic::aead::MAX_UDP_PAYLOAD,
        !shut_out(run[k].slots[c], ev_peer(h[at])),
    ensures
        given_to_another(h, ls, at, j) || turn_took(h, cfg, ls, led_of(run, units, k).0.ls[j], at, j),
{
    hide(server_ok_run);
    let (s, d, from) = (run[k], ev_data(h[at]), ev_peer(h[at]));
    let (q, l) = (s.slots[c].q, led_of(run, units, k).0.ls[j]);
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(q) && q.v_conn_spec().v_tokens_in_sync()) by {
        reveal(slots_sound);
        reveal(tokens_synced);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    lemma_slot_paths(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, l, s.slots[c], d, from);
    assert(d.len() >= 21) by {
        reveal(token_alone);
    }
    crate::reset_out::lemma_held_takes(s.slots[c], d, from);
    lemma_own_route(h, cfg, run, units, ls, k, c, j, at);
    if !given_to_another(h, ls, at, j) {
        lemma_open_facts(h, cfg, run, units, k, c, j, d, from);
        lemma_open_unit(h, cfg, run, units, ls, k, c, j, at);
    }
}

/// Where the connection's datagrams went, and that it sends to where this one came from.
#[verifier::spinoff_prover]
proof fn lemma_open_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, d: Seq<u8>, from: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        view_known(h, cfg, led_of(run, units, k).0.ls[j], run[k].slots[c]),
        slot_sound(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, led_of(run, units, k).0.ls[j].acts, d, from),
    ensures
        slot_path(h, led_of(run, units, k).0.ls[j].acts, run[k].slots[c]),
        addrs_apart(run[k].slots[c].addrs),
        holds_addr(run[k].slots[c], from),
        d.len() >= 21,
{
    hide(run_ok);
    hide(server_ok_run);
    lemma_slot_paths(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, led_of(run, units, k).0.ls[j], run[k].slots[c], d, from);
    assert(d.len() >= 21) by {
        reveal(token_alone);
    }
    crate::reset_out::lemma_token_addr(h, cfg, run, units, k, c, j, d, from);
}

/// The unit that took it up, the table leading it to the connection.
#[verifier::spinoff_prover]
proof fn lemma_open_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < h.len(),
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
        unit_ok(run[k], units[k], run[k + 1]),
        view_known(h, cfg, led_of(run, units, k).0.ls[j], run[k].slots[c]),
        slot_sound(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
        ev_data(h[at]).len() <= quic::aead::MAX_UDP_PAYLOAD,
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c),
        holds_addr(run[k].slots[c], ev_peer(h[at])),
        !shut_out(run[k].slots[c], ev_peer(h[at])),
        slot_path(h, led_of(run, units, k).0.ls[j].acts, run[k].slots[c]),
        addrs_apart(run[k].slots[c].addrs),
    ensures
        turn_took(h, cfg, ls, led_of(run, units, k).0.ls[j], at, j),
{
    hide(slot_path);
    hide(addrs_apart);
    hide(server_ok_run);
    hide(run_ok);
    reveal(turn_took);
    let (s, l) = (run[k], led_of(run, units, k).0.ls[j]);
    lemma_own_unit(h, cfg, l, s, units[k], run[k + 1], c);
    if unit_reset(s, run[k + 1], c) {
        lemma_dgram_unit(units[k]);
        lemma_open_reset(h, cfg, run, units, ls, k, c, j);
    } else {
        lemma_open_taken(h, cfg, run, units, ls, k, c, j, at);
    }
}

/// A datagram's unit is neither of these.
proof fn lemma_dgram_unit(u: Unit)
    requires
        u is Datagram,
    ensures
        !(u is Transmit || u is Observe),
{
}

/// The unit reset it.
#[verifier::spinoff_prover]
proof fn lemma_open_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        !(units[k] is Transmit || units[k] is Observe),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        unit_reset(run[k], run[k + 1], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(unit_reset);
    lemma_own_led(h, cfg, run, units, ls, k, c, j);
}

/// The datagram was given to the open connection of slot `c` (`met_run::gave_to`).
#[verifier::spinoff_prover]
proof fn lemma_gave_to(old: SpecServer, u: Unit, c: ConnId)
    requires
        u is Datagram,
        route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c),
        old.slots.contains_key(c),
        !shut_out(old.slots[c], u->Datagram_from),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        met_run::gave_to(old, u, c),
{
}

/// `receive` processed a packet of it.
#[verifier::spinoff_prover]
proof fn lemma_open_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        unit_processed(run[k], units[k], run[k + 1], c),
        !shut_out(run[k].slots[c], units[k]->Datagram_from),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k + 1].slots.contains_key(c),
    ensures
        opened_by_one(ls, at),
{
    reveal(unit_processed);
    lemma_gave_to(run[k], units[k], c);
    lemma_own_taken(h, cfg, run, units, ls, k, c, j, at);
}

/// The server processed a packet of the datagram: the life has its act.
#[verifier::spinoff_prover]
proof fn lemma_own_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k + 1].slots.contains_key(c),
        run[k + 1].slots[c].q.h3s.conn.rx_log.len() > run[k].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        opened_by_one(ls, at),
{
    lemma_opened_then(h, cfg, run, units, k, c, j, at);
    lemma_opened_later(h, cfg, run, units, ls, k + 1, j, at);
}

/// The unit's packet is an act of the life after it.
#[verifier::spinoff_prover]
proof fn lemma_opened_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k + 1].slots.contains_key(c),
        run[k + 1].slots[c].q.h3s.conn.rx_log.len() > run[k].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        j < led_of(run, units, k + 1).0.ls.len(),
        opened_in_life(led_of(run, units, k + 1).0.ls[j], at),
{
    hide(server_ok_run);
    hide(run_ok);
    let (q, n) = (run[k].slots[c].q, run[k + 1].slots[c].q);
    let (l, m) = (led_of(run, units, k).0.ls[j], led_of(run, units, k + 1).0.ls[j]);
    lemma_own_acts(h, cfg, run, units, k, c, j);
    lemma_rx_both(h, cfg, run, units, k, c);
    lemma_opened_by(l, m, q.log, n.log, at, draw_ix(run[k].hist));
}

/// Life `z` opened a packet of `h[at]`.
spec fn opened_in_life(z: Life, at: int) -> bool {
    exists|i: int| 0 <= i < z.acts.len() && ((#[trigger] z.acts[i]) matches Act::Opened { at: n, .. } && n == at)
}

/// What a life did, it did: a packet opened then is one some life of the run opened.
#[verifier::spinoff_prover]
proof fn lemma_opened_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        opened_in_life(led_of(run, units, k).0.ls[j], at),
    ensures
        opened_by_one(ls, at),
{
    hide(server_ok_run);
    hide(led_of);
    let m = led_of(run, units, k).0.ls[j];
    lemma_lives_then(h, cfg, run, units, ls, k, j);
    let i = choose|i: int| 0 <= i < m.acts.len() && ((#[trigger] m.acts[i]) matches Act::Opened { at: n, .. } && n == at);
    assert(ls[j].acts.take(m.acts.len() as int)[i] == ls[j].acts[i]);
    assert(ls[j].acts[i] == m.acts[i]);
}

/// The life after the unit has what the connection logged in it.
#[verifier::spinoff_prover]
proof fn lemma_own_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        run[k].slots[c].q.log.is_prefix_of(run[k + 1].slots[c].q.log),
        j < led_of(run, units, k + 1).0.ls.len(),
        led_of(run, units, k + 1).0.who.contains_key(c) && led_of(run, units, k + 1).0.who[c] == j,
        (led_of(run, units, k).0.ls[j].acts + heard_more(led_of(run, units, k).0.ls[j], run[k].slots[c].q.log, run[k + 1].slots[c].q.log,
            run[k].hist.len() as int, draw_ix(run[k].hist))).is_prefix_of(led_of(run, units, k + 1).0.ls[j].acts),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, new));
    lemma_led_step(h, cfg, run, units, k);
    met_run::lemma_given_step(old, u, new, c);
    lemma_acts_kept(h, cfg, run, units, k, c, j);
}

/// The unit kept the slot's life its own.
#[verifier::spinoff_prover]
proof fn lemma_acts_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        0 <= k < units.len(),
        unit_step(run[k], units[k], run[k + 1]),
        world_ok(run[k], led_of(run, units, k).0),
        met_run::gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < led_of(run, units, k + 1).0.ls.len(),
        (led_of(run, units, k).0.ls[j].acts + heard_more(led_of(run, units, k).0.ls[j], run[k].slots[c].q.log, run[k + 1].slots[c].q.log,
            run[k].hist.len() as int, draw_ix(run[k].hist))).is_prefix_of(led_of(run, units, k + 1).0.ls[j].acts),
{
    met_run::lemma_unit_acts(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), c);
}

/// The connection's record of the packets it processed is the log's, before the unit and after it.
#[verifier::spinoff_prover]
proof fn lemma_rx_both(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
    ensures
        run[k].slots[c].q.h3s.conn.rx_log.len() == got_pkts(run[k].slots[c].q.log).len(),
        run[k + 1].slots[c].q.h3s.conn.rx_log.len() == got_pkts(run[k + 1].slots[c].q.log).len(),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(got_pkts);
    crate::gone_kept::lemma_rx_view(h, cfg, run, units, k, c);
    crate::gone_kept::lemma_rx_view(h, cfg, run, units, k + 1, c);
}

/// More packets in the log after the step: an act of the life says one was opened at `at`.
#[verifier::spinoff_prover]
proof fn lemma_opened_by(l: Life, m: Life, a: Seq<quictls::glue::TlsCall>, b: Seq<quictls::glue::TlsCall>, at: int, r: int)
    requires
        a.is_prefix_of(b),
        got_pkts(b).len() > got_pkts(a).len(),
        (l.acts + heard_more(l, a, b, at, r)).is_prefix_of(m.acts),
    ensures
        opened_in_life(m, at),
{
    hide(got_pkts);
    hide(heard_more);
    let p = got_pkts(b)[got_pkts(a).len() as int];
    assert(got_pkts(b).skip(got_pkts(a).len() as int)[0] == p);
    assert(m.acts.is_prefix_of(m.acts));
    met_run::lemma_entered_act(l, a, b, m, m, at, r, p);
    let i = choose|i: int| l.acts.len() <= i < m.acts.len() && ((#[trigger] m.acts[i]) matches Act::Opened { at: n, p: x, .. } && n == at && x == p);
    assert(m.acts[i] is Opened);
}

/// The server shut the datagram out: the life takes none from there.
#[verifier::spinoff_prover]
proof fn lemma_shut_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int) -> (e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        run[k].cfg == cfg,
        at < h.len(),
        h[at] is Recv,
        run[k + 1].hist.len() == at + 1,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        shut_out(run[k].slots[c], ev_peer(h[at])),
    ensures
        brought(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, e),
        !takes_from(h, led_of(run, units, k).0.ls[j].acts, ev_peer(h[at])),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_here(h, cfg, run, units, ls, k, c, j, at);
    lemma_brought(h, cfg, run[k], c, w.ls[j], w2.ls[j], ls[j], at);
    lemma_takes_none(h, cfg, run, units, k, c, j, at);
    w2.ls[j].acts.len() as int
}

/// A life of an open connection takes no datagram from where its server shuts one out.
#[verifier::spinoff_prover]
proof fn lemma_takes_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        shut_out(run[k].slots[c], ev_peer(h[at])),
    ensures
        !takes_from(h, led_of(run, units, k).0.ls[j].acts, ev_peer(h[at])),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_view_known(h, cfg, run, units, k, c);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    crate::birthplace::lemma_homes(h, cfg, run, units, k);
    lemma_paths_there(h, cfg, run, units, k);
    reveal(view_known);
    crate::heard_out::lemma_shut_out(h, cfg, s, w, c, ev_peer(h[at]));
}

/// What the unit leaves of the history, where the datagram goes to a slot.
#[verifier::spinoff_prover]
proof fn lemma_heard_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, at: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        units[k]->Datagram_now == ev_now(h[at]),
        at == run[k].hist.len(),
        run[k].slots.contains_key(c),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Existing(c)
            || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c),
    ensures
        run[k + 1].hist.len() == at + 1,
{
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(unit_turn(run[k], units[k]));
}

/// A slot that the `Told`'s view still has was there at every view since the datagram: the units between are the shell's own calls, which make none.
proof fn lemma_slot_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k < units.len(),
        forall|m: int| i <= m < k ==> #[trigger] units[m] is Slot,
        run[k].slots.contains_key(c),
    ensures
        run[i].slots.contains_key(c),
    decreases k - i,
{
    if i < k {
        let x = units[k - 1];
        assert(x is Slot);
        assert(unit_ok(run[k - 1], x, run[k]));
        assert(unit_step(run[k - 1], x, run[k]));
        lemma_slot_stays(h, cfg, run, units, i, k - 1, c);
    }
}

/// So its life is the same one at each.
proof fn lemma_who_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k < units.len(),
        forall|m: int| i < m < k ==> #[trigger] units[m] is Slot,
        run[i].slots.contains_key(c),
        run[k].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == led_of(run, units, i).0.who[c],
    decreases k - i,
{
    hide(server_ok_run);
    if i < k {
        if i < k - 1 {
            lemma_slot_stays(h, cfg, run, units, i + 1, k, c);
        }
        assert(crate::gone::stays(run, c, i, i + 1));
        crate::gone_told::lemma_who_back(h, cfg, run, units, i, i + 1, c);
        crate::wrote::lemma_led_heard(h, cfg, run, units, i + 1);
        assert(led_of(run, units, i + 1).0.who.dom().contains(c));
        if i + 1 < k {
            lemma_who_since(h, cfg, run, units, i + 1, k, c);
        }
    }
}

/// A token looked for on every path of the address counts.
proof fn lemma_counts(s: SpecSlot, d: Seq<u8>, from: Addr)
    requires
        held_at(s, d.subrange(d.len() - 16, d.len() as int), from),
    ensures
        counts_token(s, d, from),
{
    reveal(holds_addr);
    let p = choose|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from;
    assert(s.q.h3s.conn.v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), p));
}

/// Every slot is sound where a datagram is taken up.
proof fn lemma_sound_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        slots_sound(run[k]),
{
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(unit_turn(run[k], units[k]));
}

/// A connection that looks for a token has a complete handshake, so it has its streams and its HTTP/3 has started: no event of theirs waits.
#[verifier::spinoff_prover]
proof fn lemma_token_heard(s: SpecServer, c: ConnId, d: Seq<u8>, from: Addr)
    requires
        slots_sound(s),
        crate::used::all_pumped(s),
        s.slots.contains_key(c),
        conn_open(s.slots[c].q),
        d.len() >= 21,
        held_at(s.slots[c], d.subrange(d.len() - 16, d.len() as int), from),
    ensures
        s.slots[c].q.h3s.conn.v_events_spec().len() == 0,
{
    let q = s.slots[c].q;
    let t = d.subrange(d.len() - 16, d.len() as int);
    assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
        reveal(slots_sound);
        reveal(slot_sound);
    }
    assert(quictls::rested::pumped(q.h3s)) by {
        reveal(crate::used::all_pumped);
    }
    assert(takes_token(s.slots[c], d, from)) by {
        assert(d.skip(d.len() - 16) =~= t);
        crate::reset_out::lemma_held_takes(s.slots[c], d, from);
    }
    reveal(takes_token);
    let p = choose|p: PathId| #[trigger] s.slots[c].addrs.contains_key(p) && s.slots[c].addrs[p] == from && q.h3s.conn.v_reset_matches_on(t, p);
    assert(quic::rfc_tokens::tokens_given(q.h3s.conn) && q.h3s.conn.cids.peer_cids.wf() && quic::rfc_resets::used_sent(q.h3s.conn));
    quic::rfc_tokens::lemma_held_complete(q.h3s.conn, t, p);
}

/// No datagram is left: one that leaves the connection it names newly draining, and processed no packet of it, drained it
/// (`drained_unfed`); with a packet processed there is an entry the life keeps.
#[verifier::spinoff_prover]
proof fn lemma_none_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        !left_at(run, units, k),
{
    let (s, t, d, from) = (run[k], run[k + 1], units[k]->Datagram_d, units[k]->Datagram_from);
    let (now, rnd) = (units[k]->Datagram_now, units[k]->Datagram_rnd);
    if route_spec(s.route, d) is Existing {
        let b = route_spec(s.route, d)->Existing_0;
        lemma_behind_held(h, cfg, run, units, k);
        assert(unit_ok(s, units[k], t)) by {
            crate::amps_named::lemma_run_step(h, cfg, run, units, k);
        }
        assert(shell_route(s, d, from) == SpecRoute::Existing(b));
        assert(dispatch_ok(s, d, from, now, rnd, t));
        let (p, q) = (s.slots[b].q, t.slots[b].q);
        if delivered(s, b, d, from, now, rnd, t) {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(s.slots[b], from, path, t.slots[b]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            quictls::told_marks::lemma_receive_got(p, d, path, now, rnd, q, ev);
            assert(q.v_conn_spec() == q.h3s.conn && p.v_conn_spec() == p.h3s.conn);
            if p.h3s.conn.rx_log.len() < q.h3s.conn.rx_log.len() {
                let i = choose|i: int| p.log.len() <= i < q.log.len() && #[trigger] q.log[i] is Got;
                assert(kept(q.log[i]));
                assert(entry_new(p.log, q.log));
            }
        } else {
            assert(p == q);
        }
    }
}

/// `b` keeps no datagram after it: it took this one and gave up keeping (`theorem::kept_unless_told`), or was shut out from it
/// and kept none.
#[verifier::spinoff_prover]
proof fn lemma_behind_kept_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        !told_left(run, units, run[k].hist.len() as int),
        0 <= k < units.len(),
        units[k] is Datagram,
        told_pair(run[k], units[k]->Datagram_d, units[k]->Datagram_from) is Some,
        behind_quiet(run, units, k),
    ensures
        ({
            let b = route_spec(run[k].route, units[k]->Datagram_d)->Existing_0;
            run[k + 1].slots.contains_key(b) && (run[k + 1].slots[b].q.stash is None || shut_out(run[k].slots[b], units[k]->Datagram_from))
        }),
{
    let (s, t, d, from) = (run[k], run[k + 1], units[k]->Datagram_d, units[k]->Datagram_from);
    let b = route_spec(s.route, d)->Existing_0;
    assert(!left_at(run, units, k));
    assert(unit_ok(s, units[k], t)) by {
        crate::amps_named::lemma_run_step(h, cfg, run, units, k);
    }
    assert(shell_route(s, d, from) == SpecRoute::Existing(b));
    let rnd = units[k]->Datagram_rnd;
    assert(dispatch_ok(s, d, from, units[k]->Datagram_now, rnd, t));
    if delivered(s, b, d, from, units[k]->Datagram_now, rnd, t) {
        reveal(crate::theorem::kept_unless_told);
    } else {
        assert(shut_out(s.slots[b], from));
    }
}

/// The datagram named `b` and ends in `c`'s token, and nothing keeps `c` from being told: the unit leaves it due, and its `Told` follows.
#[verifier::spinoff_prover]
proof fn lemma_behind_due(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, at: int) -> (i: int)
    requires
        server_ok_run(h, cfg, run, units),
        crate::told_token::all_told(run, units),
        !told_left(run, units, at),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        at == run[k].hist.len(),
        run[k].slots.contains_key(c),
        behind_token(run[k], c, h[at]),
        behind_quiet(run, units, k),
    ensures
        k < i < units.len(),
        told_follows_at(run, units, i, k),
        units[i] is Told && units[i]->Told_c == c && units[i]->Told_d == ev_data(h[at]),
{
    hide(server_ok_run);
    reveal(behind_token);
    let (d, from, s) = (ev_data(h[at]), ev_peer(h[at]), run[k]);
    let b = route_spec(s.route, d)->Existing_0;
    assert(!left_at(run, units, k));
    assert(token_owner(s, d, from) == Some(c));
    lemma_behind_held(h, cfg, run, units, k);
    assert(took_none(s.slots[b].q, run[k + 1].slots[b].q));
    assert(slots_sound(s)) by {
        lemma_sound_at(h, cfg, run, units, k);
    }
    assert(s.slots[c].q.h3s.conn.v_events_spec().len() == 0) by {
        crate::used::lemma_all_pumped(h, cfg, run, units, k);
        lemma_token_heard(s, c, d, from);
    }
    assert(told_pair(s, d, from) == Some((b, c))) by {
        assert(holds_addr(s.slots[c], from));
        assert(counts_token(s.slots[c], d, from)) by {
            lemma_counts(s.slots[c], d, from);
        }
        assert(conn_open(s.slots[c].q));
        assert(b != c);
        assert(s.slots.contains_key(c));
    }
    assert(run[k + 1].slots[b].q.stash is None || shut_out(s.slots[b], from)) by {
        lemma_behind_kept_none(h, cfg, run, units, k);
    }
    assert(left_due(s, d, from, run[k + 1]) == Some(c));
    assert(crate::told_token::told_for(run, units, k)) by {
        reveal(crate::told_token::all_told);
    }
    choose|i: int| k < i < units.len() && #[trigger] told_follows_at(run, units, i, k)
}

/// The `Told` at `i` is `c`'s, follows the datagram at `at`, and resets `c`.
#[verifier::opaque]
spec fn told_then(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Ev, at: int) -> bool {
    &&& units[i] is Told
    &&& run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c)
    &&& run[i].hist.len() == at + 1 && run[i].hist.last() == x
    &&& x is Recv
    &&& reset_now(Some(run[i].slots[c].q), run[i + 1].slots[c].q, ev_data(x))
}

/// A `Told` that follows the datagram at `k` has its connection, and resets it.
#[verifier::spinoff_prover]
proof fn lemma_follows_resets(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, x: Ev, at: int)
    requires
        told_follows_at(run, units, i, k),
        units[i] is Told && units[i]->Told_c == c && units[i]->Told_d == ev_data(x),
        run[i].hist.len() == at + 1 && run[i].hist.last() == x,
        x is Recv,
    ensures
        run[i].slots.contains_key(c),
        told_then(run, units, i, c, x, at),
{
    hide(reset_now);
    hide(tell_due);
    reveal(told_then);
    assert(run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c) && reset_now(Some(run[i].slots[c].q), run[i + 1].slots[c].q, ev_data(x)));
}

/// A `Told` follows one datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_follows_one(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, e: int)
    requires
        told_follows_at(run, units, i, k),
        told_follows_at(run, units, i, e),
        0 <= k < i,
        0 <= e < i,
    ensures
        e == k,
{
    hide(reset_now);
    hide(tell_due);
    if e < k {
        assert(units[k] is Slot);
    } else if k < e {
        assert(units[e] is Slot);
    }
}

/// The datagram `x` names another connection than `c`, and ends in a token that `c`, open, looks for.
#[verifier::opaque]
spec fn behind_token(s: SpecServer, c: ConnId, x: Ev) -> bool {
    let (d, from) = (ev_data(x), ev_peer(x));
    &&& s.slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& route_spec(s.route, d) is Existing
    &&& route_spec(s.route, d) != SpecRoute::Existing(c)
    &&& d.len() >= 21
    &&& token_owner(s, d, from) == Some(c)
    &&& held_at(s.slots[c], d.subrange(d.len() - 16, d.len() as int), from)
}

/// Slot `c` leads the same life at `i` as at `k`.
#[verifier::opaque]
spec fn same_who(run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId) -> bool {
    led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == led_of(run, units, k).0.who[c]
}

/// Only the shell's own calls are between units `k` and `i`.
#[verifier::opaque]
spec fn calls_between(units: Seq<Unit>, k: int, i: int) -> bool {
    forall|m: int| k < m < i ==> #[trigger] units[m] is Slot
}

/// That `Told` stands at the history the datagram's unit left, with only the shell's calls between.
#[verifier::spinoff_prover]
proof fn lemma_behind_hist(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId, x: Ev, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < i < units.len(),
        units[k] is Datagram,
        units[i] is Told,
        told_follows_at(run, units, i, k),
        units[i]->Told_c == c && units[i]->Told_d == ev_data(x),
        run[k + 1].hist.len() == at + 1 && run[k + 1].hist.last() == x,
        x is Recv,
    ensures
        told_then(run, units, i, c, x, at),
        run[i].slots.contains_key(c),
        run[i].hist == run[k + 1].hist,
        calls_between(units, k, i),
{
    hide(server_ok_run);
    hide(run_ok);
    assert(crate::told_clean::told_run(h, cfg, run, units)) by {
        reveal(crate::told_clean::told_run);
    }
    let e = crate::told_clean::lemma_told_unit_at(h, cfg, run, units, i);
    lemma_follows_one(run, units, i, k, e);
    assert forall|m: int| k < m < i implies #[trigger] units[m] is Slot by {
        reveal(told_follows_at);
    }
    reveal(calls_between);
    lemma_follows_resets(run, units, i, k, c, x, at);
}

/// The slot of a `Told` at `i`, which the run has, leads the life it did at the datagram.
#[verifier::spinoff_prover]
proof fn lemma_behind_who(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < i < units.len(),
        calls_between(units, k, i),
        run[k].slots.contains_key(c),
        run[i].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        same_who(run, units, k, i, c),
{
    hide(server_ok_run);
    hide(led_of);
    reveal(calls_between);
    lemma_slot_stays(h, cfg, run, units, k + 1, i, c);
    lemma_who_since(h, cfg, run, units, k, k + 1, c);
    lemma_who_since(h, cfg, run, units, k + 1, i, c);
    reveal(same_who);
}

/// What `lemma_behind_told` is asked of. Closed where it is only handed on.
#[verifier::opaque]
spec fn behind_case(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int) -> bool {
    &&& (server_ok_run(h, cfg, run, units))
    &&& (run_ok(h, cfg, run, units))
    &&& (lives_are(run, units, ls))
    &&& (crate::told_token::all_told(run, units))
    &&& (!told_left(run, units, at))
    &&& (behind_quiet(run, units, k))
    &&& (0 <= k < units.len())
    &&& (units[k] is Datagram)
    &&& (units[k]->Datagram_d == ev_data(h[at]))
    &&& (units[k]->Datagram_from == ev_peer(h[at]))
    &&& (at == run[k].hist.len())
    &&& (at < h.len())
    &&& (h[at] is Recv)
    &&& (at < run[k + 1].hist.len() && run[k + 1].hist[at] == h[at])
    &&& (run[k + 1].hist.len() == at + 1)
    &&& (run[k].slots.contains_key(c))
    &&& (led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j)
    &&& (0 <= j < led_of(run, units, k).0.ls.len())
    &&& (behind_token(run[k], c, h[at]))
}

/// ... from the atom alone.
#[verifier::spinoff_prover]
proof fn lemma_behind_cased(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        behind_case(h, cfg, run, units, ls, k, c, j, at),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, at),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(told_left);
    hide(led_of);
    hide(reset_now);
    hide(told_follows_at);
    reveal(behind_case);
    let i = lemma_behind_due(h, cfg, run, units, k, c, at);
    lemma_behind_then(h, cfg, run, units, ls, k, i, c, j, at);
}

/// So `c`'s life was reset by it.
#[verifier::spinoff_prover]
proof fn lemma_behind_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        crate::told_token::all_told(run, units),
        !told_left(run, units, at),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        at < run[k + 1].hist.len() && run[k + 1].hist[at] == h[at],
        run[k + 1].hist.len() == at + 1,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        behind_token(run[k], c, h[at]),
        behind_quiet(run, units, k),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, at),
{
    assert(behind_case(h, cfg, run, units, ls, k, c, j, at)) by {
        reveal(behind_case);
    }
    lemma_behind_cased(h, cfg, run, units, ls, k, c, j, at);
}

proof fn lemma_last_is(s: Seq<Ev>, at: int, x: Ev)
    requires
        0 <= at < s.len(),
        s.len() == at + 1,
        s[at] == x,
    ensures
        s.last() == x,
{
}

/// The rest of it, from the `Told`.
#[verifier::spinoff_prover]
proof fn lemma_behind_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, i: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < i < units.len(),
        units[k] is Datagram,
        units[i] is Told && units[i]->Told_c == c && units[i]->Told_d == ev_data(h[at]),
        told_follows_at(run, units, i, k),
        at == run[k].hist.len(),
        at < run[k + 1].hist.len() && run[k + 1].hist[at] == h[at],
        run[k + 1].hist.len() == at + 1,
        h[at] is Recv,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, at),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(reset_now);
    hide(told_follows_at);
    lemma_last_is(run[k + 1].hist, at, h[at]);
    lemma_behind_hist(h, cfg, run, units, k, i, c, h[at], at);
    lemma_behind_who(h, cfg, run, units, k, i, c);
    lemma_behind_reset(h, cfg, run, units, ls, k, i, c, h[at], j, at);
}

/// The `Told`'s act, seen from the datagram's unit.
#[verifier::spinoff_prover]
proof fn lemma_behind_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, i: int, c: ConnId, x: Ev, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < i < units.len(),
        told_then(run, units, i, c, x, at),
        same_who(run, units, k, i, c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, at),
{
    assert(led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j) by {
        reveal(same_who);
    }
    lemma_no_shorter(h, cfg, run, units, k, i, j);
    lemma_told_place(h, cfg, run, units, ls, i, c, x, j, at);
    lemma_reset_later(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, i).0.ls[j].acts.len() as int, at);
}

/// A reset after the first `n` acts is one after the first `m`.
proof fn lemma_reset_later(l: Life, m: int, n: int, at: int)
    requires
        m <= n,
        reset_then(l, n, at),
    ensures
        reset_then(l, m, at),
{
    let e = choose|e: int| n <= e < l.acts.len() && #[trigger] l.acts[e] == (Act::Reset { at });
    assert(l.acts[e] == (Act::Reset { at }));
}

/// A life's acts are no shorter later.
#[verifier::spinoff_prover]
proof fn lemma_no_shorter(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= i <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < led_of(run, units, i).0.ls.len(),
        led_of(run, units, i).0.ls[j].acts.len() >= led_of(run, units, k).0.ls[j].acts.len(),
    decreases i - k,
{
    hide(led_of);
    if k < i {
        lemma_no_shorter(h, cfg, run, units, k, i - 1, j);
        crate::wrote::lemma_led_longer(h, cfg, run, units, i - 1, j);
    }
}

/// The `Told` at `i`, after the datagram's unit at `k`, reset the life.
#[verifier::spinoff_prover]
proof fn lemma_told_place(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, x: Ev, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        told_then(run, units, i, c, x, at),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, i).0.ls[j].acts.len() as int, at),
{
    hide(server_ok_run);
    reveal(told_then);
    let (r, r2) = (led_of(run, units, i), led_of(run, units, i + 1));
    let (old, u, new, p) = (run[i], units[i], run[i + 1], place_of(run, units, i));
    lemma_led_step(h, cfg, run, units, i);
    assert(r2 == led_next(old, u, new, p, r));
    crate::reset_out::lemma_told_act(old, u, new, p, r, c, j);
    lemma_lives_then(h, cfg, run, units, ls, i + 1, j);
    lemma_then_on(r2.0.ls[j], ls[j], r.0.ls[j].acts.len() as int, at);
}

/// Every datagram that was not left, whatever its first bytes name.
#[verifier::spinoff_prover]
pub proof fn lemma_all_behind_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        crate::told_token::all_told(run, units),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        all_behind_heard(h, cfg, run, units, ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    reveal(all_behind_heard);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && !told_left(run, units, at)
        implies unlucky_turn(h, ls, at) || given_to_another(h, ls, at, j) || own_heard(h, cfg, ls[j], whole(run, units, ls)[j], at) || opened_by_one(ls, at) by {
        assert(to_hear(h, run, units, ls, at, j)) by {
            reveal(to_hear);
        }
        lemma_one_own(h, cfg, run, units, ls, at, j);
        reveal(one_met);
    }
}

/// What `lemma_one_token` has of the run and the life. Closed where it is only handed on.
#[verifier::opaque]
spec fn token_case(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int) -> bool {
    &&& (run_told(h, cfg, run, units, ls))
    &&& (server_ok_run(h, cfg, run, units))
    &&& (run_ok(h, cfg, run, units))
    &&& (lives_are(run, units, ls))
    &&& (all_ticked(h, ls))
    &&& (1 <= at < h.len())
    &&& (h[at] is Recv)
    &&& (0 <= j < ls.len())
    &&& (to_hear(h, run, units, ls, at, j))
    &&& (0 <= k < units.len())
    &&& took_at(h, run, units, k, at)
    &&& (run[k].cfg == cfg)
    &&& (run[k].slots.contains_key(c))
    &&& (led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j)
    &&& (0 <= j < led_of(run, units, k).0.ls.len())
    &&& (run[k].slots[c].q.h3s.conn.v_phase_spec() is Open)
    &&& (token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])))
    &&& (ticks_ok(h, ls[j]))
    &&& (until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at))
    &&& (there_by(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int))
    &&& (had_by(ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int))
    &&& (ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int) == led_of(run, units, k).0.ls[j].acts)
}

/// A life that heard it as a reset.
#[verifier::spinoff_prover]
proof fn lemma_met_reset(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int, m: int)
    requires
        0 <= j < ls.len(),
        there_by(h, ls[j], at, m),
        had_by(ls[j], at, m),
        reset_then(ls[j], m, at),
    ensures
        one_met(h, cfg, ls, ms, at, j),
{
    reveal(own_heard);
    reveal(one_met);
}

/// ... or one that takes nothing from there.
#[verifier::spinoff_prover]
proof fn lemma_met_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int, m: int, e: int)
    requires
        0 <= j < ls.len(),
        there_by(h, ls[j], at, m),
        had_by(ls[j], at, m),
        !takes_from(h, ls[j].acts.take(m), ev_peer(h[at])),
        brought(h, ls[j], at, m, e),
    ensures
        one_met(h, cfg, ls, ms, at, j),
{
    reveal(own_heard);
    reveal(one_met);
}

/// ... or for which it did what `turn_took` says.
#[verifier::spinoff_prover]
proof fn lemma_met_took(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, l: Life, at: int, j: int)
    requires
        0 <= j < ls.len(),
        there_by(h, ls[j], at, l.acts.len() as int),
        had_by(ls[j], at, l.acts.len() as int),
        turn_took(h, cfg, ls, l, at, j),
    ensures
        one_met(h, cfg, ls, ms, at, j),
{
    reveal(turn_took);
    reveal(own_heard);
    reveal(one_met);
}

/// A datagram's unit appends the datagram alone.
proof fn lemma_one_event(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) is Existing,
        at == run[k].hist.len(),
    ensures
        run[k + 1].hist.len() == at + 1,
{
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(unit_turn(run[k], units[k]));
}

/// Where the table names a connection, the shell takes the datagram there.
proof fn lemma_shell_existing(s: SpecServer, d: Seq<u8>, from: Addr, c: ConnId)
    requires
        route_spec(s.route, d) == SpecRoute::Existing(c),
    ensures
        shell_route(s, d, from) == SpecRoute::Existing(c),
{
}

/// Its first bytes name another, which it was told behind (`Unit::Told`).
#[verifier::spinoff_prover]
proof fn lemma_token_behind_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
        !given_to_another(h, ls, at, j),
        route_spec(run[k].route, ev_data(h[at])) != SpecRoute::Existing(c),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) != SpecRoute::Reset(c),
    ensures
        crate::told_token::all_told(run, units) && !told_left(run, units, at),
        behind_token(run[k], c, h[at]),
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(shell_route);
    reveal(token_case);
    reveal(took_at);
    lemma_table_to(h, cfg, run, units, ls, k, c, j, at);
    assert(crate::told_token::all_told(run, units) && !told_left(run, units, at)) by {
        reveal(to_hear);
    }
    assert(behind_token(run[k], c, h[at])) by {
        reveal(behind_token);
    }
}

/// The slot that the datagram's ID names is there, before its unit and after.
#[verifier::spinoff_prover]
proof fn lemma_behind_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) is Existing,
    ensures
        ({
            let b = route_spec(run[k].route, units[k]->Datagram_d)->Existing_0;
            run[k].slots.contains_key(b) && run[k + 1].slots.contains_key(b)
        }),
{
    hide(server_ok_run);
    let (s, t, d, from, now, rnd) = (run[k], run[k + 1], units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now,
        units[k]->Datagram_rnd);
    assert(unit_ok(s, units[k], t)) by {
        crate::amps_named::lemma_run_step(h, cfg, run, units, k);
    }
    assert(shell_route(s, d, from) == SpecRoute::Existing(route_spec(s.route, d)->Existing_0));
    assert(dispatch_ok(s, d, from, now, rnd, t));
}

/// The unit's datagram names `b`, and entry `i` of its log is the step's.
#[verifier::opaque]
spec fn left_in(run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId, i: int) -> bool {
    &&& route_spec(run[k].route, units[k]->Datagram_d) == SpecRoute::Existing(b)
    &&& run[k].slots.contains_key(b)
    &&& run[k + 1].slots.contains_key(b)
    &&& entry_at(run[k].slots[b].q.log, run[k + 1].slots[b].q.log, i)
}

/// A unit that is not left, though `b` did take something of the datagram: the log gained an entry that `b`'s life keeps.
#[verifier::spinoff_prover]
proof fn lemma_left_entry(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Ev) -> (r: (ConnId, int))
    requires
        !left_at(run, units, k),
        units[k]->Datagram_d == ev_data(x),
        units[k]->Datagram_from == ev_peer(x),
        behind_token(run[k], c, x),
        !behind_quiet(run, units, k),
        ({
            let b = route_spec(run[k].route, units[k]->Datagram_d)->Existing_0;
            run[k].slots.contains_key(b) && run[k + 1].slots.contains_key(b) && !drained_unfed(run[k].slots[b].q, run[k + 1].slots[b].q)
        }),
    ensures
        left_in(run, units, k, r.0, r.1),
{
    reveal(behind_token);
    reveal(left_in);
    reveal(entry_at);
    let b = route_spec(run[k].route, units[k]->Datagram_d)->Existing_0;
    let (p, q) = (run[k].slots[b].q.log, run[k + 1].slots[b].q.log);
    assert(entry_new(p, q));
    let i = choose|i: int| p.len() <= i < q.len() && (#[trigger] q[i] is Got || q[i] is Bad) && kept(q[i]);
    (b, i)
}

/// `lives_are`, closed: unfolded beside a unit's later view it runs away.
#[verifier::opaque]
spec fn lives_kept(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>) -> bool {
    lives_are(run, units, ls)
}

/// Where `b` took or refused a packet of the datagram, its life has the act.
#[verifier::spinoff_prover]
proof fn lemma_behind_entered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, at: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_kept(run, units, ls),
        !left_at(run, units, k),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        at == run[k].hist.len(),
        behind_token(run[k], c, h[at]),
        !behind_quiet(run, units, k),
        all_ticked(h, ls),
        at < h.len(),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        !given_to_another(h, ls, at, j),
    ensures
        opened_by_one(ls, at),
{
    hide(opened_by_one);
    hide(server_ok_run);
    hide(run_ok);
    hide(left_at);
    hide(behind_quiet);
    hide(route_spec);
    assert(route_spec(run[k].route, units[k]->Datagram_d) is Existing) by {
        reveal(behind_token);
    }
    lemma_behind_held(h, cfg, run, units, k);
    let b0 = route_spec(run[k].route, units[k]->Datagram_d)->Existing_0;
    if drained_unfed(run[k].slots[b0].q, run[k + 1].slots[b0].q) {
        assert(b0 != c) by {
            reveal(behind_token);
        }
        lemma_drained_takes(h, cfg, run, units, k, b0);
        assert(lives_are(run, units, ls)) by {
            reveal(lives_kept);
        }
        lemma_other_takes(h, cfg, run, units, ls, k, b0, c, j, at);
    }
    let (b, i) = lemma_left_entry(run, units, k, c, h[at]);
    lemma_behind_took(h, cfg, run, units, ls, k, b, i, at);
}

/// The case's lives, closed.
#[verifier::spinoff_prover]
proof fn lemma_case_lives(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
    ensures
        lives_kept(run, units, ls),
{
    reveal(token_case);
    reveal(lives_kept);
}

/// The case's unit.
#[verifier::spinoff_prover]
proof fn lemma_case_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
    ensures
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        at == run[k].hist.len(),
{
    reveal(token_case);
    reveal(took_at);
}

/// The case's lives and history, for the life that was given the token.
#[verifier::spinoff_prover]
proof fn lemma_case_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
    ensures
        all_ticked(h, ls),
        at < h.len(),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
{
    reveal(token_case);
    reveal(took_at);
}

/// The unit of a datagram routed to `b` delivers it, or leaves every slot as it was (one shut out).
#[verifier::spinoff_prover]
proof fn lemma_behind_delivered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) == SpecRoute::Existing(b),
    ensures
        delivered(run[k], b, units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now, units[k]->Datagram_rnd, run[k + 1])
            || run[k + 1].slots == run[k].slots,
{
    hide(server_ok_run);
    let (s, t, d, from) = (run[k], run[k + 1], units[k]->Datagram_d, units[k]->Datagram_from);
    let (now, rnd) = (units[k]->Datagram_now, units[k]->Datagram_rnd);
    assert(unit_ok(s, units[k], t)) by {
        crate::amps_named::lemma_run_step(h, cfg, run, units, k);
    }
    assert(shell_route(s, d, from) == SpecRoute::Existing(b));
    assert(dispatch_ok(s, d, from, now, rnd, t));
}

/// ... so `b` looked for the token on the path the datagram took.
#[verifier::spinoff_prover]
proof fn lemma_drained_path(s: SpecServer, b: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, t: SpecServer) -> (path: PathId)
    requires
        delivered(s, b, d, from, now, rnd, t),
        drained_unfed(s.slots[b].q, t.slots[b].q),
    ensures
        d.len() >= 21,
        s.slots[b].q.h3s.conn.v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), path),
        path < quic::path::MAX_PATHS,
        s.slots[b].addrs.contains_key(path) ==> s.slots[b].addrs[path] == from,
        !s.slots[b].addrs.contains_key(path) ==> forall|q: PathId| #[trigger] s.slots[b].addrs.contains_key(q) ==> s.slots[b].addrs[q] != from,
{
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s.slots[b], from, path, t.slots[b]) && #[trigger] receive_step(s.slots[b].q,
        d, path, now, rnd, t.slots[b].q, ev) && kept_unless_told(s, b, d, from, path, now, rnd, t.slots[b].q, ev);
    quictls::resets::lemma_receive_token(s.slots[b].q, d, path, now, rnd, t.slots[b].q, ev);
    path
}

/// A slot is sound, and each path of a datagram it sent has its address, as some acts have it.
#[verifier::spinoff_prover]
proof fn lemma_slot_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId) -> (acts: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(b),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        units[k] is Datagram,
    ensures
        slot_sound(run[k].slots[b].q),
        slot_path(h, acts, run[k].slots[b]),
        addrs_apart(run[k].slots[b].addrs),
{
    hide(server_ok_run);
    hide(run_ok);
    assert(slot_sound(run[k].slots[b].q)) by {
        assert(slots_sound(run[k])) by {
            lemma_sound_at(h, cfg, run, units, k);
        }
        reveal(slots_sound);
    }
    lemma_view_known(h, cfg, run, units, k, b);
    lemma_slot_paths(h, cfg, run, units, k, b);
    led_of(run, units, k).0.ls[led_of(run, units, k).0.who[b]].acts
}

/// Delivered and fed nothing: the path the datagram took is held (the slot's facts by `lemma_slot_facts`).
#[verifier::spinoff_prover]
proof fn lemma_drained_held(h: Seq<Ev>, s: SpecServer, b: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, t: SpecServer, acts: Seq<Act>)
    -> (path: PathId)
    requires
        delivered(s, b, d, from, now, rnd, t),
        drained_unfed(s.slots[b].q, t.slots[b].q),
        slot_sound(s.slots[b].q),
        slot_path(h, acts, s.slots[b]),
        addrs_apart(s.slots[b].addrs),
    ensures
        path_held(h, acts, s.slots[b], d, from, path),
{
    hide(delivered);
    hide(drained_unfed);
    hide(slot_path);
    hide(addrs_apart);
    let path = lemma_drained_path(s, b, d, from, now, rnd, t);
    lemma_path_hold(h, acts, s.slots[b], d, from, path);
    path
}

/// Where `b` drained and processed nothing of the datagram: the path it took, on which `b` looked for the token.
#[verifier::spinoff_prover]
proof fn lemma_drained_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId) -> (r: (PathId, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) == SpecRoute::Existing(b),
        run[k].slots.contains_key(b),
        run[k + 1].slots.contains_key(b),
        drained_unfed(run[k].slots[b].q, run[k + 1].slots[b].q),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
    ensures
        path_held(h, r.1, run[k].slots[b], units[k]->Datagram_d, units[k]->Datagram_from, r.0),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(delivered);
    hide(route_spec);
    let (s, d, from) = (run[k], units[k]->Datagram_d, units[k]->Datagram_from);
    lemma_behind_delivered(h, cfg, run, units, k, b);
    assert(delivered(s, b, d, from, units[k]->Datagram_now, units[k]->Datagram_rnd, run[k + 1])) by {
        reveal(drained_unfed);
    }
    let acts = lemma_slot_facts(h, cfg, run, units, k, b);
    let path = lemma_drained_held(h, s, b, d, from, units[k]->Datagram_now, units[k]->Datagram_rnd, run[k + 1], acts);
    (path, acts)
}

/// Where `b` drained and processed nothing of the datagram, it takes it as its reset.
#[verifier::spinoff_prover]
proof fn lemma_drained_takes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, b: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) == SpecRoute::Existing(b),
        run[k].slots.contains_key(b),
        run[k + 1].slots.contains_key(b),
        drained_unfed(run[k].slots[b].q, run[k + 1].slots[b].q),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
    ensures
        takes_token(run[k].slots[b], units[k]->Datagram_d, units[k]->Datagram_from),
        units[k]->Datagram_d.len() >= 21,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(route_spec);
    hide(drained_unfed);
    let (path, acts) = lemma_drained_found(h, cfg, run, units, k, b);
    lemma_path_takes(h, acts, run[k].slots[b], units[k]->Datagram_d, units[k]->Datagram_from, path);
}

/// The case's facts that `lemma_behind_entered` asks for.
#[verifier::spinoff_prover]
proof fn lemma_token_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
        !given_to_another(h, ls, at, j),
        route_spec(run[k].route, ev_data(h[at])) != SpecRoute::Existing(c),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) != SpecRoute::Reset(c),
    ensures
        !left_at(run, units, k),
        behind_token(run[k], c, h[at]),
{
    hide(shell_route);
    hide(route_spec);
    lemma_token_behind_at(h, cfg, run, units, ls, at, k, c, j);
    lemma_case_unit(h, cfg, run, units, ls, at, k, c, j);
}

/// Behind the token where `b` took something of the datagram: that alone meets the clause.
#[verifier::spinoff_prover]
proof fn lemma_token_entered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
        !given_to_another(h, ls, at, j),
        route_spec(run[k].route, ev_data(h[at])) != SpecRoute::Existing(c),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) != SpecRoute::Reset(c),
        !behind_quiet(run, units, k),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(left_at);
    hide(behind_quiet);
    lemma_token_facts(h, cfg, run, units, ls, at, k, c, j);
    lemma_case_unit(h, cfg, run, units, ls, at, k, c, j);
    lemma_case_lives(h, cfg, run, units, ls, at, k, c, j);
    lemma_case_given(h, cfg, run, units, ls, at, k, c, j);
    lemma_behind_entered(h, cfg, run, units, ls, k, c, at, j);
    reveal(one_met);
}

/// ... (its spinoff apart: the facts first)
#[verifier::spinoff_prover]
proof fn lemma_token_behind(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
        !given_to_another(h, ls, at, j),
        route_spec(run[k].route, ev_data(h[at])) != SpecRoute::Existing(c),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) != SpecRoute::Reset(c),
        behind_quiet(run, units, k),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(shell_route);
    lemma_token_behind_at(h, cfg, run, units, ls, at, k, c, j);
    reveal(token_case);
    reveal(took_at);
    let m = led_of(run, units, k).0.ls[j].acts.len() as int;
    lemma_table_to(h, cfg, run, units, ls, k, c, j, at);
    lemma_one_event(h, cfg, run, units, k, at);
    lemma_behind_told(h, cfg, run, units, ls, k, c, j, at);
    lemma_met_reset(h, cfg, ls, whole(run, units, ls), at, j, m);
}

/// The table led it here, by the ID or by the token; either way the unit hears it from there.
#[verifier::spinoff_prover]
proof fn lemma_token_shut_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
        !given_to_another(h, ls, at, j),
        shut_out(run[k].slots[c], ev_peer(h[at])),
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c),
    ensures
        !takes_from(h, ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int), ev_peer(h[at])),
        exists|e: int| #[trigger] brought(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, e),
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(shell_route);
    reveal(token_case);
    reveal(took_at);
    let w = led_of(run, units, k).0;
    let m = w.ls[j].acts.len() as int;
    lemma_table_to(h, cfg, run, units, ls, k, c, j, at);
    if route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) {
        lemma_shell_existing(run[k], ev_data(h[at]), ev_peer(h[at]), c);
    }
    lemma_heard_on(h, cfg, run, units, k, c, at);
    let e = lemma_shut_life(h, cfg, run, units, ls, k, c, j, at);
    assert(brought(h, ls[j], at, m, e));
    assert(ls[j].acts.take(m) == w.ls[j].acts);
}

#[verifier::spinoff_prover]
proof fn lemma_token_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
        !given_to_another(h, ls, at, j),
        shut_out(run[k].slots[c], ev_peer(h[at])),
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(shell_route);
    lemma_token_shut_at(h, cfg, run, units, ls, at, k, c, j);
    reveal(token_case);
    reveal(took_at);
    let m = led_of(run, units, k).0.ls[j].acts.len() as int;
    let e = choose|e: int| #[trigger] brought(h, ls[j], at, m, e);
    lemma_met_shut(h, cfg, ls, whole(run, units, ls), at, j, m, e);
}

/// ... or it was taken from the address the life is on.
#[verifier::spinoff_prover]
proof fn lemma_token_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
        !given_to_another(h, ls, at, j),
        !shut_out(run[k].slots[c], ev_peer(h[at])),
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(shell_route);
    hide(there_by);
    hide(had_by);
    reveal(token_case);
    reveal(took_at);
    let s = run[k];
    let w = led_of(run, units, k).0;
    let m = w.ls[j].acts.len() as int;
    lemma_table_to(h, cfg, run, units, ls, k, c, j, at);
    lemma_open_own(h, cfg, run, units, ls, k, c, j, at);
    lemma_met_took(h, cfg, ls, whole(run, units, ls), w.ls[j], at, j);
}

/// ... of a life that was open and looks for the datagram's token.
#[verifier::spinoff_prover]
proof fn lemma_one_token(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        token_case(h, cfg, run, units, ls, at, k, c, j),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    hide(run_ok);
    hide(shell_route);
    let s = run[k];
    assert(0 <= j < ls.len() && units[k] is Datagram) by {
        reveal(token_case);
        reveal(took_at);
    reveal(took_at);
    }
    if given_to_another(h, ls, at, j) {
        reveal(one_met);
    } else if route_spec(s.route, ev_data(h[at])) != SpecRoute::Existing(c) && shell_route(s, ev_data(h[at]), ev_peer(h[at])) != SpecRoute::Reset(c) {
        if behind_quiet(run, units, k) {
            lemma_token_behind(h, cfg, run, units, ls, at, k, c, j);
        } else {
            lemma_token_entered(h, cfg, run, units, ls, at, k, c, j);
        }
    } else if shut_out(s.slots[c], ev_peer(h[at])) {
        lemma_token_shut(h, cfg, run, units, ls, at, k, c, j);
    } else {
        lemma_token_open(h, cfg, run, units, ls, at, k, c, j);
    }
}

/// What makes the server's part of datagram `at` for life `j` known: it names no other, or its `Told` was seen to.
#[verifier::opaque]
spec fn to_hear(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int) -> bool {
    names_no_other(h, ls, at, j) || crate::told_token::all_told(run, units) && !told_left(run, units, at)
}

/// Unit `k` took up the datagram `h[at]`.
#[verifier::opaque]
spec fn took_at(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int) -> bool {
    &&& units[k] is Datagram && units[k]->Datagram_d == ev_data(h[at]) && units[k]->Datagram_from == ev_peer(h[at])
    &&& units[k]->Datagram_now == ev_now(h[at])
    &&& at == run[k].hist.len()
    &&& run[k].hist.is_prefix_of(h)
    &&& at < run[k + 1].hist.len() && run[k + 1].hist[at] == h[at]
    // no unit takes a longer one (`unit_step`)
    &&& ev_data(h[at]).len() <= quic::aead::MAX_UDP_PAYLOAD
}

/// The unit that took up the datagram `h[at]`, and what it left of the history.
#[verifier::spinoff_prover]
proof fn lemma_unit_at_recv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, at: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        1 <= at < h.len(),
        h[at] is Recv,
    ensures
        0 <= k < units.len(),
        units[k] is Dropped || took_at(h, run, units, k, at),
        units[k] is Dropped ==> at == run[k].hist.len() && run[k].hist.is_prefix_of(h) && units[k]->Dropped_d == ev_data(h[at]) && units[k]->Dropped_from == ev_peer(h[at]),
        units[k] is Dropped ==> starved(units[k]->Dropped_pool, run[k].route, draw_od(run[k].route, units[k]->Dropped_d)),
{
    hide(server_ok_run);
    reveal(took_at);
    let k = lemma_added(h, cfg, run, units, at);
    let (s, u) = (run[k], units[k]);
    assert(s.hist.is_prefix_of(h));
    if u is Datagram {
        assert(unit_ok(s, u, run[k + 1]));
        assert(ev_data(h[at]).len() <= quic::aead::MAX_UDP_PAYLOAD);
    }
    k
}

/// What `lemma_one_own` says of a life that was there. Closed where it is only handed on.
#[verifier::opaque]
spec fn one_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int) -> bool {
    given_to_another(h, ls, at, j) || own_heard(h, cfg, ls[j], ms[j], at) || opened_by_one(ls, at)
}

/// A life that was not there, or was gone, has nothing to hear.
proof fn lemma_heard_vacuous(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int)
    requires
        !(until_tick(l, tick_of(h, at)) is Some && !gone_by(l, at)),
    ensures
        own_heard(h, cfg, l, y, at),
{
    reveal(own_heard);
}

/// ... of one whose connection was over by then.
#[verifier::spinoff_prover]
proof fn lemma_met_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        took_at(h, run, units, k, at),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        there_by(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        had_by(ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(led_of);
    assert(at == run[k].hist.len()) by {
        reveal(took_at);
    }
    crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k, c, j);
    reveal(own_heard);
    reveal(one_met);
}

/// ... of one that does not look for the token.
#[verifier::spinoff_prover]
proof fn lemma_met_unknown(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int, m: int)
    requires
        0 <= j < ls.len(),
        there_by(h, ls[j], at, m),
        had_by(ls[j], at, m),
        sent_known(h, ls[j].acts.take(m)),
        !token_alone(h, ls[j].acts.take(m), ev_data(h[at]), ev_peer(h[at])),
    ensures
        one_met(h, cfg, ls, ms, at, j),
{
    reveal(own_heard);
    reveal(one_met);
    let l = ls[j];
    assert(token_not(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at]))) by {
        reveal(token_alone);
    }
}

/// An open one that looks for the token: `lemma_one_token`'s facts.
#[verifier::spinoff_prover]
proof fn lemma_token_made(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        to_hear(h, run, units, ls, at, j),
        0 <= k < units.len(),
        took_at(h, run, units, k, at),
        until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at),
        run[k].cfg == cfg,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots.contains_key(c),
        0 <= j < led_of(run, units, k).0.ls.len(),
        there_by(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        had_by(ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int) == led_of(run, units, k).0.ls[j].acts,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    reveal(token_case);
    lemma_one_token(h, cfg, run, units, ls, at, k, c, j);
}

/// ... of an open one that does not look for the token.
#[verifier::spinoff_prover]
proof fn lemma_open_blind(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        took_at(h, run, units, k, at),
        run[k].cfg == cfg,
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < ls.len(),
        there_by(h, ls[j], at, m),
        had_by(ls[j], at, m),
        ls[j].acts.take(m) == led_of(run, units, k).0.ls[j].acts,
        !token_alone(h, ls[j].acts.take(m), ev_data(h[at]), ev_peer(h[at])),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    assert(units[k] is Datagram && run[k].hist.is_prefix_of(h)) by {
        reveal(took_at);
    }
    crate::reset_out::lemma_known_at(h, cfg, run, units, k, c);
    lemma_met_unknown(h, cfg, ls, whole(run, units, ls), at, j, m);
}

/// ... of an open one.
#[verifier::spinoff_prover]
proof fn lemma_one_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        to_hear(h, run, units, ls, at, j),
        0 <= k < units.len(),
        took_at(h, run, units, k, at),
        until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at),
        run[k].cfg == cfg,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots.contains_key(c),
        0 <= j < led_of(run, units, k).0.ls.len(),
        there_by(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        had_by(ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int) == led_of(run, units, k).0.ls[j].acts,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    hide(shell_route);
    let w = led_of(run, units, k).0;
    let m = w.ls[j].acts.len() as int;
    if token_alone(h, ls[j].acts.take(m), ev_data(h[at]), ev_peer(h[at])) {
        assert(ls[j].acts.take(m) =~= w.ls[j].acts);
        lemma_token_made(h, cfg, run, units, ls, at, k, c, j);
    } else {
        lemma_open_blind(h, cfg, run, units, ls, at, k, c, j, m);
    }
}

/// ... by the state of the slot that led it.
#[verifier::spinoff_prover]
proof fn lemma_one_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        to_hear(h, run, units, ls, at, j),
        0 <= k < units.len(),
        took_at(h, run, units, k, at),
        until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at),
        run[k].cfg == cfg,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots.contains_key(c),
        0 <= j < led_of(run, units, k).0.ls.len(),
        there_by(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        had_by(ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int) == led_of(run, units, k).0.ls[j].acts,
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    hide(led_of);
    hide(shell_route);
    let s = run[k];
    let w = led_of(run, units, k).0;
    let m = w.ls[j].acts.len() as int;
        if !(s.slots[c].q.h3s.conn.v_phase_spec() is Open) {
            lemma_met_over(h, cfg, run, units, ls, at, k, c, j);
        } else {
            lemma_one_open(h, cfg, run, units, ls, at, k, c, j);
        }
}


/// The slot that led life `j` when the datagram came.
#[verifier::spinoff_prover]
proof fn lemma_slot_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, j: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        took_at(h, run, units, k, at),
        at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at),
    ensures
        run[k].cfg == cfg,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots.contains_key(c),
        0 <= j < led_of(run, units, k).0.ls.len(),
        there_by(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        had_by(ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int) == led_of(run, units, k).0.ls[j].acts,
{
    assert(units[k] is Datagram && run[k].hist.is_prefix_of(h) && at == run[k].hist.len()) by {
        reveal(took_at);
    }
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    lemma_there_then(h, cfg, run, units, ls, k, j, at)
}

/// ... of a life that was there when the datagram came.
#[verifier::spinoff_prover]
proof fn lemma_one_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, k: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        to_hear(h, run, units, ls, at, j),
        0 <= k < units.len(),
        took_at(h, run, units, k, at),
        until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at),
    ensures
        one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    let c = lemma_slot_at(h, cfg, run, units, ls, at, k, j);
    lemma_one_slot(h, cfg, run, units, ls, at, k, c, j);
}

/// One datagram, one life.
#[verifier::spinoff_prover]
proof fn lemma_one_own(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        to_hear(h, run, units, ls, at, j),
    ensures
        unlucky_turn(h, ls, at) || one_met(h, cfg, ls, whole(run, units, ls), at, j),
{
    hide(server_ok_run);
    assert(all_ticked(h, ls)) by {
        reveal(all_ticked);
    }
    let k = lemma_unit_at_recv(h, cfg, run, units, at);
    if units[k] is Dropped {
        let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
        assert(unlucky(h, ls, r));
        return;
    }
    if until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at) {
        lemma_one_there(h, cfg, run, units, ls, at, k, j);
    } else {
        lemma_heard_vacuous(h, cfg, ls[j], whole(run, units, ls)[j], at);
        reveal(one_met);
    }
}

/// The table leads an open connection's datagram to it.
#[verifier::spinoff_prover]
proof fn lemma_table_to(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        run[k].cfg == cfg,
        at < h.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
    ensures
        ev_data(h[at]).len() >= 21,
        held_at(run[k].slots[c], ev_data(h[at]).subrange(ev_data(h[at]).len() - 16, ev_data(h[at]).len() as int), ev_peer(h[at])),
        given_to_another(h, ls, at, j) || route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Existing(c) || shell_route(run[k], ev_data(h[at]), ev_peer(h[at]))
            == SpecRoute::Reset(c) || !names_no_other(h, ls, at, j) && route_spec(run[k].route, ev_data(h[at])) is Existing && token_owner(run[k], ev_data(h[at]),
            ev_peer(h[at])) == Some(c),
{
    hide(server_ok_run);
    let (s, d) = (run[k], ev_data(h[at]));
    let q = s.slots[c].q;
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(q) && q.v_conn_spec().v_tokens_in_sync()) by {
        reveal(slots_sound);
        reveal(tokens_synced);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    lemma_slot_paths(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, led_of(run, units, k).0.ls[j], s.slots[c], d, ev_peer(h[at]));
    assert(d.len() >= 21) by {
        reveal(token_alone);
    }
    crate::reset_out::lemma_held_takes(s.slots[c], d, ev_peer(h[at]));
    lemma_own_route(h, cfg, run, units, ls, k, c, j, at);
}

/// Every one.
#[verifier::spinoff_prover]
pub proof fn lemma_all_own_resets_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        all_own_resets_heard(h, cfg, ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    reveal(all_own_resets_heard);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && names_no_other(h, ls, at, j)
        implies unlucky_turn(h, ls, at) || given_to_another(h, ls, at, j) || own_heard(h, cfg, ls[j], whole(run, units, ls)[j], at) || opened_by_one(ls, at) by {
        assert(to_hear(h, run, units, ls, at, j)) by {
            reveal(to_hear);
        }
        lemma_one_own(h, cfg, run, units, ls, at, j);
        reveal(one_met);
    }
}

} // verus!
