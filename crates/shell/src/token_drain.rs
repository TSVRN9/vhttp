//! Why a connection drained or is over, where a reset token of the client's is the only reason (RFC 9000 §10.3.1): the datagram that ended in
//! it came no earlier than the last packet taken. `gone` says only that some datagram of the history did. By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::{lemma_took_last, took};
use crate::drain_told::lemma_unit_as;
use crate::drained::{lemma_unit_has, lives_grown};
use crate::exact::*;
use crate::strip::*;
use crate::gone::*;
use crate::gone_told::{lemma_logs_as, logs_as};
use crate::heard::{raw, raw1};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::acts_in;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::numbered::spent_all;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::rfc_conn::{pkt_closes, pkt_retires};
use quic::rfc_tokens::{token_at, token_told};
use quic::route::{ConnId, SpecRoute};
use quic::api_spec::numbered::spent_count;
use quic::frame::SpecFrame;
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::ends::*;
use quictls::resets::{drained_by, last_retires, peer_closed, tail_of};
use quictls::shut::{call_at, lemma_shut};
use crate::units_g::qsg_needs::lemma_qsg_paths;

verus! {

/// A datagram of `s` ends in a token of the client's, and no packet of `a` is of a later one.
#[verifier::opaque]
pub open spec fn late_token(s: Seq<Ev>, v: SpecConn, a: Seq<Act>) -> bool {
    exists|n: int, x: Seq<u8>|
        0 <= n < s.len() && #[trigger] ends_with(s[n], x) && #[trigger] token_told(v.rx_log, x) && forall|z: int|
            0 <= z < a.len() ==> ((#[trigger] a[z]) matches Act::Opened { at, .. } ==> at <= n)
}

/// ... and the connection takes no packet any more.
pub open spec fn by_token(s: Seq<Ev>, v: SpecConn, a: Seq<Act>) -> bool {
    !(v.v_phase_spec() is Open) && !(v.v_phase_spec() is Closing) && late_token(s, v, a)
}

/// What ends a connection for good that is no reset token.
#[verifier::opaque]
pub open spec fn ended_else(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let v = run[k].slots[c].q.h3s.conn;
    ||| closed_sent(v)
    ||| peer_end(v)
    ||| v.rx_log.len() > 0 && pkt_retires(v.rx_log.last())
    ||| spent_all(v.out_log)
    ||| held_since(run, units, k, c)
    ||| timed_since(run, units, k, c)
    ||| run[k].last_now == u64::MAX
}

/// At view `k` slot `c`, which leads the life with the acts `a`.
#[verifier::opaque]
pub open spec fn drain_why(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>) -> bool {
    let v = run[k].slots[c].q.h3s.conn;
    &&& v.v_phase_spec() is Draining ==> peer_end(v) || by_token(run[k].hist, v, a)
    &&& v.v_phase_spec() is Closed ==> ended_else(run, units, k, c) || by_token(run[k].hist, v, a)
}

#[verifier::opaque]
pub open spec fn view_acts(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> Seq<Act> {
    let w = led_of(run, units, k).0;
    w.ls[w.who[c]].acts
}

/// The acts of view `k` took the packets the connection did.
proof fn lemma_took_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        took(h, view_acts(run, units, k, c), run[k].slots[c].q.h3s.conn.rx_log),
{
    reveal(view_acts);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    let w = led_of(run, units, k).0;
    lemma_logs_as(h, run[k], w.ls[w.who[c]], run[k].slots[c].q);
    reveal(logs_as);
}

proof fn lemma_got_len(h: Seq<Ev>, a: Seq<Act>, m: int)
    requires
        0 <= m <= a.len(),
    ensures
        got_pkts(raw(h, a.take(m))).len() <= got_pkts(raw(h, a)).len(),
    decreases a.len(),
{
    if m < a.len() {
        let q = a.drop_last();
        assert(raw(h, a) =~= raw(h, q).push(raw1(h, a.last())));
        lemma_got_push(raw(h, q), raw1(h, a.last()));
        assert(q.take(m) =~= a.take(m));
        lemma_got_len(h, q, m);
    } else {
        assert(a.take(m) =~= a);
    }
}

/// Acts that took no more packets than those they began with opened none since.
proof fn lemma_no_new(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, rx: Seq<RxPkt>)
    requires
        a.is_prefix_of(b),
        took(h, a, rx),
        took(h, b, rx),
    ensures
        forall|z: int| a.len() <= z < b.len() ==> !((#[trigger] b[z]) is Opened),
    decreases b.len(),
{
    if b.len() > a.len() {
        let q = b.drop_last();
        assert(q.take(a.len() as int) =~= a);
        lemma_took_last(h, b, rx);
        if b.last() is Opened {
            lemma_got_len(h, q, a.len() as int);
            assert(got_pkts(raw(h, a)).len() == rx.len());
            assert(got_pkts(raw(h, q)).len() == rx.drop_last().len());
            assert(false);
        }
        lemma_no_new(h, a, q, rx);
        assert forall|z: int| a.len() <= z < b.len() implies !((#[trigger] b[z]) is Opened) by {
            if z < q.len() {
                assert(q[z] == b[z]);
            }
        }
    }
}

/// A token that drained a connection is one of the datagram that the unit took up.
#[verifier::spinoff_prover]
proof fn lemma_drain_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (r: (int, Seq<u8>))
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        u is Datagram || u is Told,
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Draining),
        new.slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_closed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
    ensures
        0 <= r.0 < new.hist.len() <= r.0 + 1,
        ends_with(new.hist[r.0], r.1),
        token_told(new.slots[c].q.h3s.conn.rx_log, r.1),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            reveal(dispatch_ok);
            let n = old.hist.len() as int;
            assert(new.hist[n] == Ev::Recv { now, from, bytes: d });
            let t = d.subrange(d.len() - 16, d.len() as int);
            match shell_route(old, d, from) {
                SpecRoute::Existing(e) => {
                    assert(e == c && delivered(old, c, d, from, now, rnd, new));
                    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                    quictls::resets::lemma_receive_drained(p, d, path, now, rnd, q, ev);
                },
                SpecRoute::Reset(e) => {
                    assert(e == c);
                    let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                    quictls::resets::lemma_reset_drained(p, t, now, q, ev);
                },
                _ => {
                    assert(false);
                },
            }
            assert(drained_by(p.h3s.conn, q.h3s.conn, tail_of(d)) || drained_by(p.h3s.conn, q.h3s.conn, Some(t)));
            (n, t)
        },
        Unit::Told { c: e, d, from, now } => {
            assert(e == c);
            let n = old.hist.len() as int - 1;
            assert(new.hist[n] == Ev::Recv { now, from, bytes: d });
            let t = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
            quictls::resets::lemma_reset_drained(p, t, now, q, ev);
            (n, t)
        },
        _ => {
            assert(false);
            (0, Seq::empty())
        },
    }
}

/// A timer that ends a closing connection whose close was never said, and that does not do so by itself: the close was held back, or the
/// space could number no packet.
#[verifier::spinoff_prover]
proof fn lemma_timer_closing(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Timer,
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
    ensures
        ended_else(run, units, i + 1, c),
{
    reveal(ended_else);
    assert(run.len() == units.len() + 1);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let x = since(run, units, i, c);
    lemma_unit_of(h, cfg, run, units, i);
    lemma_over(h, cfg, run, units, i, c);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let none = Seq::<Ev>::empty();
    assert(state_told(none, old.last_now, x, p.h3s.conn)) by {
        reveal(state_told);
    }
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
        timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
    if e == c {
        lemma_over_timeout(p, now, rnd.conn, q, ev);
        lemma_qsg_paths(p, q, 0);
        lemma_held_same(p, q);
        assert(call_at(p, q, now));
        lemma_shut(p, q, now);
        lemma_state_call(none, now, x, p.h3s.conn, q.h3s.conn, None, 0, true);
        assert(state_told(none, now, Else { timed: x.timed || timer_alone(p.h3s.conn, now) && true, ..x }, q.h3s.conn));
        reveal(state_told);
        assert(!token_end(none, q.h3s.conn));
    }
    lemma_since_next(run, units, i, c);
}

/// A connection that takes no packet any more keeps the token that drained it.
#[verifier::spinoff_prover]
proof fn lemma_late_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.rx_log == run[i].slots[c].q.h3s.conn.rx_log,
        view_acts(run, units, i, c).is_prefix_of(view_acts(run, units, i + 1, c)),
        late_token(run[i].hist, run[i].slots[c].q.h3s.conn, view_acts(run, units, i, c)),
    ensures
        late_token(run[i + 1].hist, run[i + 1].slots[c].q.h3s.conn, view_acts(run, units, i + 1, c)),
{
    reveal(late_token);
    let (old, new) = (run[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let (x, y) = (view_acts(run, units, i, c), view_acts(run, units, i + 1, c));
    lemma_unit_of(h, cfg, run, units, i);
    lemma_took_view(h, cfg, run, units, i, c);
    lemma_took_view(h, cfg, run, units, i + 1, c);
    lemma_no_new(h, x, y, a.rx_log);
    let (n, t) = choose|n: int, t: Seq<u8>|
        0 <= n < old.hist.len() && #[trigger] ends_with(old.hist[n], t) && #[trigger] token_told(a.rx_log, t) && forall|z: int|
            0 <= z < x.len() ==> ((#[trigger] x[z]) matches Act::Opened { at, .. } ==> at <= n);
    assert(new.hist[n] == old.hist[n]) by {
        assert(old.hist[n] == new.hist.take(old.hist.len() as int)[n]);
    }
    assert forall|z: int| 0 <= z < y.len() implies ((#[trigger] y[z]) matches Act::Opened { at, .. } ==> at <= n) by {
        if z < x.len() {
            assert(y[z] == x[z]);
        }
    }
    assert(ends_with(new.hist[n], t) && token_told(b.rx_log, t));
}

/// What ended a closed connection that was no token still does.
#[verifier::spinoff_prover]
proof fn lemma_else_kept(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        quic::conn::log_grown(run[i].slots[c].q.h3s.conn.out_log, run[i + 1].slots[c].q.h3s.conn.out_log),
        run[i + 1].slots[c].q.h3s.conn.rx_log == run[i].slots[c].q.h3s.conn.rx_log,
        run[i].last_now <= run[i + 1].last_now,
        ended_else(run, units, i, c),
    ensures
        ended_else(run, units, i + 1, c),
{
    reveal(ended_else);
    let (a, b) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    lemma_since_next(run, units, i, c);
    quic::api_spec::numbered::lemma_spent_grown(a.out_log, b.out_log);
    if closed_sent(a) {
        let n = choose|n: int| 0 <= n < a.v_out_log().len() && quictls::shut::closes_it(#[trigger] a.v_out_log()[n]);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(b);
        assert(quictls::shut::closes_it(b.v_out_log()[n]));
    }
}

/// Of a slot that the unit made: no token drains a connection in the unit that accepts it.
#[verifier::spinoff_prover]
proof fn lemma_why_born(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Seq<Act>)
    requires
        0 <= i < units.len(),
        unit_ok(run[i], units[i], run[i + 1]),
        !run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
    ensures
        drain_why(run, units, i + 1, c, y),
{
    reveal(drain_why);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let b = new.slots[c].q.h3s.conn;
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let c0 = lemma_over_accept(d, 0, now, r, tp, new.slots[c].q, ev);
    reveal(call_over);
    reveal(ended_else);
    assert(c0.v_phase_spec() is Open);
    if b.v_phase_spec() is Draining {
        assert(peer_closed(c0, b));
        assert(pkt_closes(b.rx_log[b.rx_log.len() - 1]));
    }
    if b.v_phase_spec() is Closed {
        assert(last_retires(c0, b));
    }
}

/// A datagram of the token's that no packet of the acts is later than.
proof fn lemma_late_new(s: Seq<Ev>, v: SpecConn, y: Seq<Act>, n: int, t: Seq<u8>)
    requires
        0 <= n < s.len(),
        n + 1 >= s.len(),
        ends_with(s[n], t),
        token_told(v.rx_log, t),
        acts_in(s, y),
    ensures
        late_token(s, v, y),
{
    reveal(late_token);
    assert forall|z: int| 0 <= z < y.len() implies ((#[trigger] y[z]) matches Act::Opened { at, .. } ==> at <= n) by {
        assert(takes(y[z], at_of(y[z])) ==> at_of(y[z]) < s.len());
    }
}

/// An open or closing connection that a unit ends for good.
#[verifier::spinoff_prover]
proof fn lemma_ends_now(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram || units[i] is Told, units[i] is Timer),
        units[i] is Timer && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed
            ==> times_out(run[i], units[i], run[i + 1], c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open || run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !(units[i] is Timer && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing),
    ensures
        ended_else(run, units, i + 1, c),
{
    reveal(ended_else);
    lemma_since_next(run, units, i, c);
}

/// A datagram or a reset that newly drains a connection: its token is late enough.
#[verifier::spinoff_prover]
proof fn lemma_drains_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Seq<Act>)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        units[i] is Datagram || units[i] is Told,
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_closed(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn),
        acts_in(run[i + 1].hist, y),
    ensures
        late_token(run[i + 1].hist, run[i + 1].slots[c].q.h3s.conn, y),
{
    lemma_unit_of(h, cfg, run, units, i);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (n, t) = lemma_drain_unit(old, u, new, c);
    lemma_late_new(new.hist, new.slots[c].q.h3s.conn, y, n, t);
}

/// What unit `i` does for slot `c`, whose acts are `x` before it and `y` after.
#[verifier::opaque]
pub open spec fn step_facts(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Seq<Act>, y: Seq<Act>) -> bool {
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    &&& crate::drain_told::moved_as(a, b, u is Datagram || u is Told, u is Timer)
    &&& !(a.v_phase_spec() is Open) && late_token(old.hist, a, x) ==> late_token(new.hist, b, y)
    &&& a.v_phase_spec() is Closed && ended_else(run, units, i, c) ==> ended_else(run, units, i + 1, c)
    &&& (a.v_phase_spec() is Open || a.v_phase_spec() is Closing) && b.v_phase_spec() is Closed ==> ended_else(run, units, i + 1, c)
    &&& (a.v_phase_spec() is Open || a.v_phase_spec() is Closing) && b.v_phase_spec() is Draining && !peer_closed(a, b)
        ==> late_token(new.hist, b, y)
}

proof fn lemma_concl(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Seq<Act>, y: Seq<Act>)
    requires
        step_facts(run, units, i, c, x, y),
        drain_why(run, units, i, c, x),
    ensures
        drain_why(run, units, i + 1, c, y),
{
    reveal(step_facts);
    reveal(drain_why);
    reveal(ended_else);
    let (a, b) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    if b.v_phase_spec() is Draining {
        if !(a.v_phase_spec() is Draining) && peer_closed(a, b) {
            assert(pkt_closes(b.rx_log[b.rx_log.len() - 1]));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fact_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open || run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
    ensures
        ended_else(run, units, i + 1, c),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    lemma_fact_moved(h, cfg, run, units, i, c);
    if u is Timer && a.v_phase_spec() is Closing {
        lemma_timer_closing(h, cfg, run, units, i, c);
    } else {
        lemma_ends_now(run, units, i, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fact_drains(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open || run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_closed(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn),
    ensures
        late_token(run[i + 1].hist, run[i + 1].slots[c].q.h3s.conn, view_acts(run, units, i + 1, c)),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    lemma_view_step(h, cfg, run, units, i, c);
    lemma_fact_moved(h, cfg, run, units, i, c);
    lemma_drains_now(h, cfg, run, units, i, c, view_acts(run, units, i + 1, c));
}

#[verifier::spinoff_prover]
proof fn lemma_fact_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        late_token(run[i].hist, run[i].slots[c].q.h3s.conn, view_acts(run, units, i, c)),
    ensures
        late_token(run[i + 1].hist, run[i + 1].slots[c].q.h3s.conn, view_acts(run, units, i + 1, c)),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    lemma_view_step(h, cfg, run, units, i, c);
    lemma_fact_moved(h, cfg, run, units, i, c);
    lemma_late_kept(h, cfg, run, units, i, c);
}

#[verifier::spinoff_prover]
proof fn lemma_fact_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        ended_else(run, units, i, c),
    ensures
        ended_else(run, units, i + 1, c),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    lemma_fact_moved(h, cfg, run, units, i, c);
    lemma_else_kept(run, units, i, c);
}

#[verifier::spinoff_prover]
proof fn lemma_fact_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
    ensures
        crate::drain_told::moved_as(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, units[i] is Datagram || units[i] is Told, units[i] is Timer),
        units[i] is Timer && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed
            ==> times_out(run[i], units[i], run[i + 1], c),
        run[i].last_now <= run[i + 1].last_now,
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    lemma_unit_of(h, cfg, run, units, i);
    lemma_moved_as(old, u, new, c);
}

/// The run gives them.
#[verifier::spinoff_prover]
proof fn lemma_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
    ensures
        step_facts(run, units, i, c, view_acts(run, units, i, c), view_acts(run, units, i + 1, c)),
{
    let (old, new) = (run[i], run[i + 1]);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    lemma_fact_moved(h, cfg, run, units, i, c);
    if !(a.v_phase_spec() is Open) && late_token(old.hist, a, view_acts(run, units, i, c)) {
        lemma_fact_late(h, cfg, run, units, i, c);
    }
    if a.v_phase_spec() is Closed && ended_else(run, units, i, c) {
        lemma_fact_else(h, cfg, run, units, i, c);
    }
    if (a.v_phase_spec() is Open || a.v_phase_spec() is Closing) && b.v_phase_spec() is Closed {
        lemma_fact_ends(h, cfg, run, units, i, c);
    }
    if (a.v_phase_spec() is Open || a.v_phase_spec() is Closing) && b.v_phase_spec() is Draining && !peer_closed(a, b) {
        lemma_fact_drains(h, cfg, run, units, i, c);
    }
    reveal(step_facts);
}

/// The step of the run, for a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_why_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        drain_why(run, units, i, c, view_acts(run, units, i, c)),
    ensures
        drain_why(run, units, i + 1, c, view_acts(run, units, i + 1, c)),
{
    lemma_facts(h, cfg, run, units, i, c);
    lemma_concl(run, units, i, c, view_acts(run, units, i, c), view_acts(run, units, i + 1, c));
}

/// What the unit does to the connection, as this reads it.
#[verifier::spinoff_prover]
proof fn lemma_moved_as(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        crate::drain_told::moved_as(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, u is Datagram || u is Told, u is Timer),
        u is Timer && old.slots[c].q.h3s.conn.v_phase_spec() is Open && new.slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(old, u, new, c),
        old.last_now <= new.last_now,
{
    lemma_unit_as(old, u, new, c);
    lemma_clock_on(old, u, new);
}

/// The server's clock never goes back.
#[verifier::spinoff_prover]
proof fn lemma_clock_on(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        old.last_now <= new.last_now,
{
}

/// What the life of a slot does over a unit: it grows, its time does not go back, and its acts are of the history.
#[verifier::spinoff_prover]
proof fn lemma_view_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
    ensures
        view_acts(run, units, i, c).is_prefix_of(view_acts(run, units, i + 1, c)),
        acts_in(run[i + 1].hist, view_acts(run, units, i + 1, c)),
{
    reveal(view_acts);
    lemma_unit_has(h, cfg, run, units, i);
    let (old, u, new, w, w3) = (run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let w2 = acts_next(old, u, new, w);
    assert(w2.who.contains_key(c));
    let j = w2.who[c];
    assert(0 <= j < w2.ls.len() && w3.ls[j].acts == w2.ls[j].acts);
    crate::recs::lemma_owned_in(new, w2, j);
    assert(w.who.dom().contains(c));
    crate::drain_told::lemma_keeps_life(old, u, new, w, c);
    assert(view_acts(run, units, i, c).is_prefix_of(view_acts(run, units, i + 1, c))) by {
        assert(lives_grown(w.ls, w2.ls));
    }
}

pub open spec fn at_of(x: Act) -> int {
    match x {
        Act::Opened { at, .. } => at,
        _ => 0,
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_drain_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        drain_why(run, units, k, c, view_acts(run, units, k, c)),
    decreases k,
{
    assert(run.len() == units.len() + 1 && run[0].slots =~= Map::empty());
    if k > 0 {
        let i = k - 1;
        if run[i].slots.contains_key(c) {
            assert(led_of(run, units, i).0.who.contains_key(c)) by {
                lemma_unit_has(h, cfg, run, units, i);
                assert(led_of(run, units, i).0.who.dom().contains(c));
            }
            lemma_drain_why(h, cfg, run, units, i, c);
            lemma_why_next(h, cfg, run, units, i, c);
        } else {
            lemma_unit_of(h, cfg, run, units, i);
            lemma_why_born(run, units, i, c, view_acts(run, units, k, c));
        }
    }
}

// =====================================================================================================================
// What the acts say
// =====================================================================================================================

/// A reason with no datagram before `h[0]` is one with none of a token's.
pub proof fn lemma_told_late(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        end_told(h, a, 0),
    ensures
        end_told_late(h, a, at),
{
    reveal(end_told);
    reveal(end_told_late);
}

/// It is blind to loss recovery's acts.
pub proof fn lemma_late_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        starts(a) && starts(b),
        strip(a) == strip(b),
        end_told_late(h, a, at),
    ensures
        end_told_late(h, b, at),
{
    crate::strip::lemma_blind(h, a);
    crate::strip::lemma_blind(h, b);
    crate::blind_gone::lemma_blind_closed(h, a);
    crate::blind_gone::lemma_blind_closed(h, b);
    reveal(end_told_late);
    if told_retire(a) {
        crate::blind_gone::lemma_retire_blind(a, b);
    }
    if asked_path(h, a) {
        crate::blind_gone::lemma_asked_blind(h, a, b);
    }
    if token_late(h, a, at) {
        let (n, i) = choose|n: int, i: int| #![trigger h[n], frames_in(h, a)[i]]
            0 <= n < at && n < h.len() && h[n] is Recv && 0 <= i < frames_in(h, a).len() && (frames_in(h, a)[i].f matches SpecFrame::NewConnectionId {
                reset_token,
                ..
            } && ev_data(h[n]).len() >= 16 && ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int) == reset_token)
                && forall|z: int| 0 <= z < a.len() ==> ((#[trigger] a[z]) matches Act::Opened { at: o, .. } ==> o <= n);
        assert forall|z: int| 0 <= z < b.len() implies ((#[trigger] b[z]) matches Act::Opened { at: o, .. } ==> o <= n) by {
            if b[z] is Opened {
                let k = crate::strip::lemma_place(a, b, z);
                assert(blank(a[k]) == blank(b[z]));
                assert(a[k]->Opened_at == b[z]->Opened_at);
            }
        }
        assert(frames_in(h, b)[i] == frames_in(h, a)[i]);
        assert(h[n] is Recv);
        assert(token_late(h, b, at));
    }
}

/// The token that drained the connection, as the acts have it.
#[verifier::spinoff_prover]
pub proof fn lemma_late_acts(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, at: int)
    requires
        took(h, a, c.rx_log),
        0 <= at <= h.len(),
        late_token(h.take(at), c, a),
    ensures
        end_told_late(h, a, at),
{
    reveal(late_token);
    reveal(end_told_late);
    let rx = c.rx_log;
    let (n, x) = choose|n: int, x: Seq<u8>|
        0 <= n < h.take(at).len() && #[trigger] ends_with(h.take(at)[n], x) && #[trigger] token_told(rx, x) && forall|z: int|
            0 <= z < a.len() ==> ((#[trigger] a[z]) matches Act::Opened { at: o, .. } ==> o <= n);
    let (i, j) = choose|i: int, j: int| #[trigger] token_at(rx, i, j, x);
    let m = crate::gone_told::lemma_frame_came(h, a, rx, i, j);
    assert(h.take(at)[n] == h[n]);
    assert(h[n] is Recv);
    assert(frames_in(h, a)[m].f is NewConnectionId);
    assert(token_late(h, a, at));
}

/// A last packet that retires IDs is told.
pub proof fn lemma_late_retired(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, at: int)
    requires
        took(h, a, rx),
        rx.len() > 0,
        pkt_retires(rx.last()),
    ensures
        end_told_late(h, a, at),
{
    reveal(end_told_late);
    let n = crate::gone_told::lemma_last_took(h, a, rx);
    let i = choose|i: int| 0 <= i < rx.last().p.frames.len() && quic::conn::retires(#[trigger] rx.last().p.frames[i]);
    assert(a[n]->Opened_p.frames[i] is NewConnectionId);
    assert(retires_at(a, n));
    assert(told_retire(a));
}

// =====================================================================================================================
// A drained connection, later
// =====================================================================================================================

/// A token that drained a connection is late enough at every later view that has it.
#[verifier::spinoff_prover]
pub proof fn lemma_late_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= p <= i <= units.len(),
        stays(run, c, p, i),
        led_of(run, units, i).0.who.contains_key(c),
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_end(run[p].slots[c].q.h3s.conn),
    ensures
        led_of(run, units, p).0.who.contains_key(c),
        late_token(run[i].hist, run[i].slots[c].q.h3s.conn, view_acts(run, units, i, c)),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing),
        run[i].slots[c].q.h3s.conn.rx_log == run[p].slots[c].q.h3s.conn.rx_log,
    decreases i - p,
{
    assert(run[p].slots.contains_key(c) && run[i].slots.contains_key(c));
    if p == i {
        lemma_drain_why(h, cfg, run, units, i, c);
        reveal(drain_why);
    } else {
        let k = i - 1;
        assert(run[k].slots.contains_key(c));
        assert(led_of(run, units, k).0.who.contains_key(c)) by {
            lemma_unit_has(h, cfg, run, units, k);
            assert(led_of(run, units, k).0.who.dom().contains(c));
        }
        assert(stays(run, c, p, k));
        lemma_late_upto(h, cfg, run, units, p, k, c);
        lemma_late_next(h, cfg, run, units, k, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_late_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing),
        late_token(run[i].hist, run[i].slots[c].q.h3s.conn, view_acts(run, units, i, c)),
    ensures
        late_token(run[i + 1].hist, run[i + 1].slots[c].q.h3s.conn, view_acts(run, units, i + 1, c)),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing),
        run[i + 1].slots[c].q.h3s.conn.rx_log == run[i].slots[c].q.h3s.conn.rx_log,
{
    lemma_fact_moved(h, cfg, run, units, i, c);
    lemma_fact_late(h, cfg, run, units, i, c);
}

/// Of the acts of view `i`, a drained connection's token.
#[verifier::spinoff_prover]
pub proof fn lemma_view_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].hist.len() <= h.len(),
        run[i].hist == h.take(run[i].hist.len() as int),
        late_token(run[i].hist, run[i].slots[c].q.h3s.conn, view_acts(run, units, i, c)),
    ensures
        end_told_late(h, view_acts(run, units, i, c), run[i].hist.len() as int),
{
    lemma_took_view(h, cfg, run, units, i, c);
    lemma_late_acts(h, view_acts(run, units, i, c), run[i].slots[c].q.h3s.conn, run[i].hist.len() as int);
}

/// A connection over with no close held back and no timer has a reason in its acts, and if a token is the only one, one that may have reset it.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c),
        !held_since(run, units, i, c),
        !timed_since(run, units, i, c),
        run[i].last_now < u64::MAX,
        run[i].hist.len() <= h.len(),
        run[i].hist == h.take(run[i].hist.len() as int),
    ensures
        end_told_late(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, run[i].hist.len() as int),
{
    let (v, at) = (run[i].slots[c].q.h3s.conn, run[i].hist.len() as int);
    let a = view_acts(run, units, i, c);
    assert(a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts) by {
        reveal(view_acts);
    }
    lemma_drain_why(h, cfg, run, units, i, c);
    reveal(drain_why);
    if ended_else(run, units, i, c) {
        reveal(ended_else);
        lemma_took_view(h, cfg, run, units, i, c);
        if v.rx_log.len() > 0 && pkt_retires(v.rx_log.last()) {
            lemma_late_retired(h, a, v.rx_log, at);
        } else {
            lemma_logs_view(h, cfg, run, units, i, c);
            crate::gone_told::lemma_logs_gone(h, a, 0, v);
            lemma_told_late(h, a, at);
        }
    } else {
        lemma_view_late(h, cfg, run, units, i, c);
    }
}

/// The acts of view `k` are the connection's logs.
proof fn lemma_logs_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        logs_as(h, view_acts(run, units, k, c), run[k].slots[c].q.h3s.conn),
{
    reveal(view_acts);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    let w = led_of(run, units, k).0;
    lemma_logs_as(h, run[k], w.ls[w.who[c]], run[k].slots[c].q);
}

/// A connection that drained with no close of the client's, at a view before the one that dropped it: the acts `e`, which are that
/// view's but for loss recovery's, have the token.
#[verifier::spinoff_prover]
pub proof fn lemma_drained_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, i: int, c: ConnId, e: Seq<Act>)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= p <= i <= units.len(),
        stays(run, c, p, i),
        led_of(run, units, i).0.who.contains_key(c),
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_end(run[p].slots[c].q.h3s.conn),
        run[i].hist.len() <= h.len(),
        run[i].hist == h.take(run[i].hist.len() as int),
        starts(e) && starts(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
        strip(e) == strip(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
    ensures
        end_told_late(h, e, run[i].hist.len() as int),
{
    let a = view_acts(run, units, i, c);
    assert(a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts) by {
        reveal(view_acts);
    }
    lemma_late_upto(h, cfg, run, units, p, i, c);
    assert(run[i].slots.contains_key(c));
    lemma_view_late(h, cfg, run, units, i, c);
    lemma_late_blind(h, a, e, run[i].hist.len() as int);
}

} // verus!
