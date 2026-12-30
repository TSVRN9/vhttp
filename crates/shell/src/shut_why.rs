//! Why a connection that drains or is over got so: what its logs or its life say, or an earlier view that had begun to close, or that a timer ended.
//! A clock read of such a connection is judged by it (`shut_ticks.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::sent_shut::no_more;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::numbered::spent_all;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::api_spec::conn_api::route_spec;
use quic::rfc_conn::pkt_closes;
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_step::*;
use quictls::resets as quietness;
use quictls::shut::closes_it;

verus! {

/// The last event of `h` is a datagram that ends in a reset token the client gave (`c`'s logs).
pub open spec fn token_last(h: Seq<Ev>, c: quic::api_spec::conn_view::SpecConn) -> bool {
    h.len() > 0 && h.last() is Recv && ev_data(h.last()).len() >= 16 && quic::rfc_resets::token_held(
        c,
        ev_data(h.last()).subrange(ev_data(h.last()).len() - 16, ev_data(h.last()).len() as int),
    )
}

/// A connection whose draining period that datagram began, its close unsent, the token one to take no more (`reset_told`): the datagram
/// retired its ID (`shut_ticks.rs`).
pub open spec fn drained_unsaid(h: Seq<Ev>, v: quic::api_spec::conn_view::SpecConn) -> bool {
    v.v_phase_spec() is Draining && v.v_close_spec() is Some && !peer_end(v) && token_last(h, v) && !quic::rfc_resets::reset_told(
        v,
        ev_data(h.last()).subrange(ev_data(h.last()).len() - 16, ev_data(h.last()).len() as int),
    )
}

/// At view `m` slot `c`, there ever since, had begun to close or drain, or a timer, the retiring of its IDs or its numbers ended it, as no later view says of it.
#[verifier::opaque]
pub open spec fn went_at(run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId) -> bool {
    stays(run, c, m, k) && ({
        ||| m < k && !no_more(run[m].slots[c].q) && times_out(run[m], units[m], run[m + 1], c)
        ||| m < k && run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing
        ||| drained_unsaid(run[m].hist, run[m].slots[c].q.h3s.conn)
        ||| retire_end(run[m].slots[c].q.h3s.conn) && !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open)
        ||| m < k && run[m].slots[c].q.h3s.conn.v_phase_spec() is Open && run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed && !closed_sent(
            run[m + 1].slots[c].q.h3s.conn)
    })
}

/// Why a connection that drains or is over at view `k` got so, its life `a` there.
#[verifier::opaque]
pub open spec fn gone_for(run: Seq<SpecServer>, units: Seq<Unit>, a: Seq<Act>, k: int, c: ConnId) -> bool {
    let v = run[k].slots[c].q.h3s.conn;
    ||| peer_end(v) || closed_sent(v)
    ||| was_reset(a)
    ||| exists|m: int| 0 <= m <= k && #[trigger] went_at(run, units, m, k, c)
}

/// A slot of view `k` leads a life there.
#[verifier::spinoff_prover]
proof fn lemma_who_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        led_of(run, units, k).0.who.contains_key(c),
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, k);
    assert(led_of(run, units, k).0.who.dom().contains(c)) by {
        reveal(world_ok);
    }
}

/// The unit at `i` of the run, and the history it adds to.
#[verifier::spinoff_prover]
proof fn lemma_unit_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
{
    hide(server_ok_run);
    assert(unit_ok(run[i], units[i], run[i + 1])) by {
        reveal(server_ok_run);
    }
    assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist);
}

/// By recursion over the views, to the one where the connection stopped being open.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        no_more(run[k].slots[c].q),
    ensures
        gone_for(run, units, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, k, c),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(server_ok_run);
        assert(false);
    }
    let i = k - 1;
    if run[i].slots.contains_key(c) && no_more(run[i].slots[c].q) {
        lemma_who_there(h, cfg, run, units, i, c);
        lemma_gone_why(h, cfg, run, units, i, c);
    }
    lemma_gone_step(h, cfg, run, units, k, c);
}

/// `lemma_gone_why`'s step: what was so at view `k - 1` is carried, or the unit is why.
#[verifier::spinoff_prover]
proof fn lemma_gone_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 < k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        no_more(run[k].slots[c].q),
        run[k - 1].slots.contains_key(c) && no_more(run[k - 1].slots[c].q) ==> gone_for(run, units, led_of(run, units, k - 1).0.ls[led_of(run, units, k - 1).0.who[c]].acts, k - 1, c),
    ensures
        gone_for(run, units, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, k, c),
{
    hide(server_ok_run);
    let i = k - 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    lemma_unit_at(h, cfg, run, units, i);
    if !old.slots.contains_key(c) {
        lemma_gone_new(run, units, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, i, c);
        return;
    }
    lemma_gone_from(h, cfg, run, units, i, c);
}

/// The life that a slot there before and after leads only grows by the unit.
#[verifier::spinoff_prover]
proof fn lemma_acts_grow(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
    ensures
        stays(run, c, i, i + 1),
        led_of(run, units, i).0.who.contains_key(c),
        ({
            let (w, w3) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            w.ls[w.who[c]].acts.is_prefix_of(w3.ls[w3.who[c]].acts)
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    let k = i + 1;
    lemma_who_there(h, cfg, run, units, i, c);
    assert(stays(run, c, i, k)) by {
        assert forall|m: int| i <= m <= k implies (#[trigger] run[m]).slots.contains_key(c) by {
            assert(m == i || m == k);
        }
    }
    lemma_who_back(h, cfg, run, units, i, k, c);
    crate::drained::lemma_unit_has(h, cfg, run, units, i);
}

/// ... for a slot there before the unit.
#[verifier::spinoff_prover]
proof fn lemma_gone_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        no_more(run[i + 1].slots[c].q),
        unit_ok(run[i], units[i], run[i + 1]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
        no_more(run[i].slots[c].q) ==> gone_for(run, units, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, i, c),
    ensures
        gone_for(run, units, led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts, i + 1, c),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(unit_ok);
    let k = i + 1;
    lemma_acts_grow(h, cfg, run, units, i, c);
    if no_more(run[i].slots[c].q) {
        let (w, w3) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_gone_kept(run, units, w.ls[w.who[c]].acts, w3.ls[w3.who[c]].acts, i, c);
    } else {
        lemma_gone_end(h, cfg, run, units, i, c);
    }
}

/// ... carried: it drained or was over already.
#[verifier::spinoff_prover]
proof fn lemma_gone_kept(run: Seq<SpecServer>, units: Seq<Unit>, x: Seq<Act>, y: Seq<Act>, i: int, c: ConnId)
    requires
        0 <= i,
        stays(run, c, i, i + 1),
        unit_ok(run[i], units[i], run[i + 1]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        no_more(run[i].slots[c].q),
        gone_for(run, units, x, i, c),
        x.is_prefix_of(y),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    crate::drain_told::lemma_unit_as(run[i], units[i], run[i + 1], c);
    lemma_gone_carry(run, units, x, y, i, c);
}

proof fn lemma_gone_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !no_more(run[i].slots[c].q),
        no_more(run[i + 1].slots[c].q),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        unit_ok(run[i], units[i], run[i + 1]),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].hist.is_prefix_of(run[i + 1].hist),
    ensures
        gone_for(run, units, led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts, i + 1, c),
{
    hide(server_ok_run);
    let k = i + 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    let w3 = led_of(run, units, k).0;
    let y = w3.ls[w3.who[c]].acts;
    assert(stays(run, c, i, k)) by {
        assert forall|m: int| i <= m <= k implies (#[trigger] run[m]).slots.contains_key(c) by {
            assert(m == i || m == k);
        }
    }
    crate::drain_told::lemma_unit_as(old, u, new, c);
    crate::drain_told::lemma_told_upto(h, cfg, run, units, k);
    assert(crate::drain_told::told_drained(run[k], w3, c)) by {
        reveal(crate::drain_told::all_told);
    }
    if u is Datagram && old.slots[c].q.h3s.conn.v_phase_spec() is Open && !quietness::peer_closed(old.slots[c].q.h3s.conn,
        new.slots[c].q.h3s.conn) && crate::drain_told::drained_reset(u, new.slots[c].q.h3s.conn) {
        crate::drain_told::lemma_reset_at_unit(h, cfg, run, units, i, c);
    }
    if u is Told && old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        lemma_told_quiet(run, units, i, c);
    }
    lemma_gone_now(run, units, y, i, c);
}

/// An open connection that a `Unit::Told` leaves not open drains quietly: only the slot told moves, by a token of an ID sent
/// with on the path (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
proof fn lemma_told_quiet(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        0 <= i < units.len(),
        units[i] is Told,
        unit_ok(run[i], units[i], run[i + 1]),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        no_more(run[i + 1].slots[c].q),
    ensures
        quietness::quiet(run[i + 1].slots[c].q.h3s.conn),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (e, d, from, now) = (u->Told_c, u->Told_d, u->Told_from, u->Told_now);
    assert(crate::told_token::told_step(old, e, d, from, now, new));
    assert(e == c);
}

/// A datagram that drains an open connection without the client's CONNECTION_CLOSE ends in a token the client gave (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
proof fn lemma_token_drained(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !quietness::peer_closed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
    ensures
        token_last(new.hist, new.slots[c].q.h3s.conn),
        new.hist.last() is Recv,
        ev_data(new.hist.last()) == u->Datagram_d,
        u->Datagram_d.len() >= 21,
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(p != q);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    let e = Ev::Recv { now, from, bytes: d };
    match shell_route(old, d, from) {
        SpecRoute::Existing(b) => {
            assert(b == c);
            assert(new.hist.last() == e);
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            quictls::resets::lemma_receive_drained(p, d, path, now, rnd, q, ev);
        },
        SpecRoute::Reset(b) => {
            assert(b == c);
            assert(new.hist.last() == e);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
            quictls::resets::lemma_reset_drained(p, tail, now, q, ev);
        },
        _ => {
            assert(false);
        },
    }
}

/// A connection over or draining in the unit that made it.
#[verifier::spinoff_prover]
proof fn lemma_gone_new(run: Seq<SpecServer>, units: Seq<Unit>, y: Seq<Act>, i: int, c: ConnId)
    requires
        0 <= i,
        unit_ok(run[i], units[i], run[i + 1]),
        !run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        no_more(run[i + 1].slots[c].q),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    reveal(gone_for);
    let v = run[i + 1].slots[c].q.h3s.conn;
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(run[i], units[i], run[i + 1], c);
    let c0 = quictls::ends::lemma_over_accept(d, 0, now, r, tp, run[i + 1].slots[c].q, ev);
    reveal(quictls::ends::call_over);
    if v.v_phase_spec() is Draining {
        assert(quictls::resets::peer_closed(c0, v));
        assert(pkt_closes(v.rx_log[v.rx_log.len() - 1]));
    }
    if v.v_phase_spec() is Closed {
        reveal(quictls::resets::last_retires);
        reveal(went_at);
        assert(retire_end(v));
        assert(stays(run, c, i + 1, i + 1));
        assert(went_at(run, units, i + 1, i + 1, c));
    }
}

/// ... by the unit that found it open or closing.
#[verifier::spinoff_prover]
proof fn lemma_gone_now(run: Seq<SpecServer>, units: Seq<Unit>, y: Seq<Act>, i: int, c: ConnId)
    requires
        0 <= i,
        stays(run, c, i, i + 1),
        !no_more(run[i].slots[c].q),
        no_more(run[i + 1].slots[c].q),
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram || units[i] is Told, units[i] is Timer),
        units[i] is Timer && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(
            run[i], units[i], run[i + 1], c),
        quietness::quiet(run[i + 1].slots[c].q.h3s.conn) && !peer_end(run[i + 1].slots[c].q.h3s.conn) ==> was_reset(y),
        unit_ok(run[i], units[i], run[i + 1]),
        // a connection told of another's datagram drains by the token alone, and sends no close (`lemma_told_quiet`)
        units[i] is Told && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> quietness::quiet(run[i + 1].slots[c].q.h3s.conn),
        units[i] is Datagram && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && !quietness::peer_closed(run[i].slots[c].q.h3s.conn,
            run[i + 1].slots[c].q.h3s.conn) && crate::drain_told::drained_reset(units[i], run[i + 1].slots[c].q.h3s.conn) ==> was_reset(y),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    reveal(gone_for);
    reveal(went_at);
    let k = i + 1;
    let (p, v) = (run[i].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn);
    assert(run[i].slots.contains_key(c) && run[k].slots.contains_key(c));
    if units[i] is Datagram && p.v_phase_spec() is Open && v.v_phase_spec() is Draining && !quietness::peer_closed(p, v) {
        lemma_token_drained(run[i], units[i], run[k], c);
    }
    if p.v_phase_spec() is Closing {
        assert(went_at(run, units, i, k, c));
    } else if v.v_phase_spec() is Draining {
        if quictls::resets::peer_closed(p, v) {
            assert(pkt_closes(v.rx_log[v.rx_log.len() - 1]));
        } else if !peer_end(v) && v.v_close_spec() is Some && !was_reset(y) {
            assert(stays(run, c, k, k));
            assert(went_at(run, units, k, k, c));
        }
    } else if p.v_phase_spec() is Open && v.v_phase_spec() is Closed && !closed_sent(v) {
        assert(went_at(run, units, i, k, c));
    } else if times_out(run[i], units[i], run[k], c) {
        assert(went_at(run, units, i, k, c));
    }
    if retire_end(v) {
        assert(stays(run, c, k, k));
        assert(went_at(run, units, k, k, c));
    }
}

/// What was so of a connection that drains or is over stays so.
#[verifier::spinoff_prover]
proof fn lemma_gone_carry(run: Seq<SpecServer>, units: Seq<Unit>, x: Seq<Act>, y: Seq<Act>, i: int, c: ConnId)
    requires
        0 <= i,
        stays(run, c, i, i + 1),
        gone_for(run, units, x, i, c),
        x.is_prefix_of(y),
        no_more(run[i].slots[c].q),
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram || units[i] is Told, units[i] is Timer),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    reveal(gone_for);
    let k = i + 1;
    let (p, v) = (run[i].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn);
    assert(v.rx_log == p.rx_log);
    if closed_sent(p) {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(p);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
        let n = choose|n: int| 0 <= n < p.v_out_log().len() && closes_it(#[trigger] p.v_out_log()[n]);
        assert(closes_it(v.v_out_log()[n]));
    }
    if was_reset(x) {
        let n = choose|n: int| 0 <= n < x.len() && (#[trigger] x[n]) is Reset;
        assert(y[n] == x[n]);
    }
    if exists|m: int| 0 <= m <= i && #[trigger] went_at(run, units, m, i, c) {
        let m = choose|m: int| 0 <= m <= i && #[trigger] went_at(run, units, m, i, c);
        reveal(went_at);
        assert(stays(run, c, m, k)) by {
            assert forall|n: int| m <= n <= k implies (#[trigger] run[n]).slots.contains_key(c) by {
                if n < k {
                    assert(m <= n <= i);
                }
            }
        }
        assert(went_at(run, units, m, k, c));
    }
}

} // verus!
