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

/// At view `m` slot `c`, there ever since, had begun to close or drain, or a timer ended it, as no later view says of it.
#[verifier::opaque]
pub open spec fn went_at(run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId) -> bool {
    stays(run, c, m, k) && ({
        ||| m < k && !no_more(run[m].slots[c].q) && times_out(run[m], units[m], run[m + 1], c)
        ||| m < k && run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing
        ||| drained_unsaid(run[m].hist, run[m].slots[c].q.h3s.conn)
    })
}

/// The last packet it took has us retire connection IDs of the client's (`retire_end`, less the second path).
pub open spec fn retired_last(v: quic::api_spec::conn_view::SpecConn) -> bool {
    v.rx_log.len() > 0 && quic::rfc_conn::pkt_retires(v.rx_log.last())
}

/// Why a connection that drains or is over at view `k` got so, its life `a` there.
#[verifier::opaque]
pub open spec fn gone_for(run: Seq<SpecServer>, units: Seq<Unit>, a: Seq<Act>, k: int, c: ConnId) -> bool {
    let v = run[k].slots[c].q.h3s.conn;
    ||| peer_end(v) || closed_sent(v) || retired_last(v) || spent_all(v.out_log)
    ||| was_reset(a)
    ||| exists|m: int| 0 <= m <= k && #[trigger] went_at(run, units, m, k, c)
}

/// A connection held at the views on both sides of unit `i`: held before it, its life only grew (split from `lemma_gone_why`
/// for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_gone_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts.is_prefix_of(
            led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts),
        stays(run, c, i, i + 1),
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram, units[i] is Timer),
{
    let k = i + 1;
    crate::drained::lemma_unit_has(h, cfg, run, units, i);
    assert(run[i].hist.is_prefix_of(run[i + 1].hist)) by {
        assert(run_ok(h, cfg, run, units));
        assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist);
    }
    crate::drain_told::lemma_unit_as(run[i], units[i], run[k], c);
    lemma_led_heard(h, cfg, run, units, i);
    assert(led_of(run, units, i).0.who.dom().contains(c));
    assert(stays(run, c, i, k)) by {
        assert forall|m: int| i <= m <= k implies (#[trigger] run[m]).slots.contains_key(c) by {
            assert(m == i || m == k);
        }
    }
    lemma_who_back(h, cfg, run, units, i, k, c);
}

/// The unit that stopped the connection (split from `lemma_gone_why` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_gone_stopped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        !no_more(run[i].slots[c].q),
        no_more(run[i + 1].slots[c].q),
    ensures
        gone_for(run, units, led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts, i + 1, c),
{
    let k = i + 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    let w3 = led_of(run, units, k).0;
    let y = w3.ls[w3.who[c]].acts;
    crate::drained::lemma_unit_has(h, cfg, run, units, i);
    assert(run[i].hist.is_prefix_of(run[i + 1].hist)) by {
        assert(run_ok(h, cfg, run, units));
        assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist);
    }
    crate::drain_told::lemma_unit_as(old, u, new, c);
    assert(stays(run, c, i, k)) by {
        assert forall|m: int| i <= m <= k implies (#[trigger] run[m]).slots.contains_key(c) by {
            assert(m == i || m == k);
        }
    }
    lemma_led_heard(h, cfg, run, units, k);
    crate::drain_told::lemma_told_upto(h, cfg, run, units, k);
    assert(crate::drain_told::told_drained(run[k], w3, c)) by {
        reveal(crate::drain_told::all_told);
    }
    if u is Datagram && old.slots[c].q.h3s.conn.v_phase_spec() is Open && !quietness::peer_closed(old.slots[c].q.h3s.conn,
        new.slots[c].q.h3s.conn) && crate::drain_told::drained_reset(u, new.slots[c].q.h3s.conn) {
        crate::drain_told::lemma_reset_at_unit(h, cfg, run, units, i, c);
    }
    lemma_gone_now(run, units, y, i, c);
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
    lemma_led_heard(h, cfg, run, units, k);
    if k == 0 {
        reveal(server_ok_run);
        assert(false);
    }
    let i = k - 1;
    crate::drained::lemma_unit_has(h, cfg, run, units, i);
    if !run[i].slots.contains_key(c) {
        assert(run[i].hist.is_prefix_of(run[k].hist)) by {
            assert(run_ok(h, cfg, run, units));
            assert(run[k].hist.take(run[i].hist.len() as int) == run[i].hist);
        }
        lemma_gone_new(run, units, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts, i, c);
        return;
    }
    lemma_gone_stays(h, cfg, run, units, i, c);
    let (w, w3) = (led_of(run, units, i).0, led_of(run, units, k).0);
    let (x, y) = (w.ls[w.who[c]].acts, w3.ls[w3.who[c]].acts);
    if no_more(run[i].slots[c].q) {
        lemma_gone_why(h, cfg, run, units, i, c);
        lemma_gone_carry(run, units, x, y, i, c);
    } else {
        lemma_gone_stopped(h, cfg, run, units, i, c);
    }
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
}

/// ... by the unit that found it open or closing.
#[verifier::spinoff_prover]
proof fn lemma_gone_now(run: Seq<SpecServer>, units: Seq<Unit>, y: Seq<Act>, i: int, c: ConnId)
    requires
        0 <= i,
        stays(run, c, i, i + 1),
        !no_more(run[i].slots[c].q),
        no_more(run[i + 1].slots[c].q),
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram, units[i] is Timer),
        units[i] is Timer && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(
            run[i], units[i], run[i + 1], c),
        quietness::quiet(run[i + 1].slots[c].q.h3s.conn) && !peer_end(run[i + 1].slots[c].q.h3s.conn) ==> was_reset(y),
        unit_ok(run[i], units[i], run[i + 1]),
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
    } else if times_out(run[i], units[i], run[k], c) {
        assert(went_at(run, units, i, k, c));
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
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram, units[i] is Timer),
    ensures
        gone_for(run, units, y, i + 1, c),
{
    reveal(gone_for);
    let k = i + 1;
    let (p, v) = (run[i].slots[c].q.h3s.conn, run[k].slots[c].q.h3s.conn);
    assert(v.rx_log == p.rx_log);
    quic::api_spec::numbered::lemma_spent_grown(p.out_log, v.out_log);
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
