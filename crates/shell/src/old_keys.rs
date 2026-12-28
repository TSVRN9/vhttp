//! RFC 9001 §6.1, §6.5 over the run: a connection that has no receive keys of the phase before the current one had a packet under the current one
//! and kept them until their time was up (`slot_olds`), which is at least three times `least_pto`, the least that the probe timeout can be for
//! this client, after a datagram that showed the current phase came. quictls says what each step does to them (`olds_held`); here it is kept over each connection, by induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gens::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::key_early::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recovered::chain_of;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::p4d::{pto3_after, SpecKeyPhase};
use quic::api_spec::pipe_step::opens_1rtt;
use quic::api_spec::walk_held::held_on;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api::*;
use quictls::api_spec::qs_held::{installed, log_ext};
use quictls::api_spec::qs_kp::{kp_timeout_next, least_pto, params_known, timed_well};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_taken::came_as;
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
use quictls::olds_held::*;
use quictls::olds_least::*;
use quictls::updates::*;
use tls::flight::Level;

verus! {

/// `h[at]` came under the current keys of the key phase `x`, and the keys before them are held for at least three times `w` from then.
pub open spec fn timed_from(h: Seq<Ev>, log: Seq<TlsCall>, x: SpecKeyPhase, w: u64, at: int) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv && x.prev_until >= pto3_after(ev_now(h[at]), w)
    &&& exists|pn: u64| #[trigger] came_as(log, ev_data(h[at]), x.gen, pn)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.  An endpoint SHOULD
//# retain old keys for some time after unprotecting a packet sent using
//# the new keys.
/// The connection `q` at the time `t`, past its first key phase: the receive keys of the phase before are gone only if a packet under the
/// current ones was opened and their time is up; the lowest number under the current ones was opened; and the time began at the datagram of one
/// such packet.
#[verifier::opaque]
pub open spec fn slot_olds(h: Seq<Ev>, q: SpecQuicServer, t: u64) -> bool {
    q.kp matches Some(x) ==> x.gen > 0 ==> {
        &&& x.prev_rx is None ==> x.first_rx is Some && t >= x.prev_until
        &&& x.first_rx matches Some(f) ==> x.rx.contains((f, x.gen)) && params_known(q.log) && exists|at: int| #[trigger] timed_from(h, q.log, x, least_pto(q.log), at)
    }
}

/// Whatever came did by the time `t`.
pub open spec fn come_by(h: Seq<Ev>, t: u64) -> bool {
    forall|at: int| 0 <= at < h.len() && (#[trigger] h[at]) is Recv ==> ev_now(h[at]) <= t
}

/// So of every connection.
#[verifier::opaque]
pub open spec fn olds_told(s: SpecServer) -> bool {
    &&& come_by(s.hist, s.last_now)
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> slot_olds(s.hist, s.slots[c].q, s.last_now)
}

// ---- one connection ------------------------------------------------------------------------------------------------------

/// A step at the time `t` from `p` to `q`, but the timer's.
#[verifier::spinoff_prover]
proof fn lemma_olds_on(h: Seq<Ev>, h2: Seq<Ev>, p: SpecQuicServer, q: SpecQuicServer, t: u64)
    requires
        slot_olds(h, p, t),
        olds_held(p.kp, q.kp, t, least_pto(q.log)),
        params_known(q.log) || first_kept(p.kp, q.kp),
        ran_ok(q.log, q.tls),
        log_ext(p.log, q.log),
        h.is_prefix_of(h2),
        come_by(h2, t),
        all_rx_came(h2, q.log, kp_rx(q.kp)),
    ensures
        slot_olds(h2, q, t),
{
    hide(least_pto);
    hide(params_known);
    reveal(slot_olds);
    if let Some(y) = q.kp {
        if y.gen > 0 {
            let w = least_pto(q.log);
            let x = lemma_from_phase(p.kp, y, t, w);
            let same = x.gen == y.gen && x.first_rx is Some;
            assert(same ==> p.kp == Some(x));
            if p.kp matches Some(z) && z.gen > 0 && z.first_rx is Some {
                lemma_least_stays(p.log, q);
            }
            if let Some(f) = y.first_rx {
                if same {
                    if y.first_rx == x.first_rx {
                        assert(x.rx.contains((f, x.gen)));
                    }
                    let at = choose|at: int| #[trigger] timed_from(h, p.log, x, w, at);
                    lemma_timed_on(h, h2, p.log, q.log, x, y, w, at);
                } else {
                    assert(kp_rx(q.kp).contains((f, y.gen)));
                    assert(came_in(h2, q.log, y.gen, f));
                    let at = choose|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv && came_as(q.log, ev_data(h2[at]), y.gen, f);
                    assert(ev_now(h2[at]) <= t);
                    assert(timed_from(h2, q.log, y, w, at));
                }
            }
        }
    }
}

/// The phase that `held_on` tells `y` from: the connection's, or its first.
proof fn lemma_from_phase(a: Option<SpecKeyPhase>, y: SpecKeyPhase, t: u64, w: u64) -> (x: SpecKeyPhase)
    requires
        olds_held(a, Some(y), t, w),
    ensures
        held_on(x, y, t, w),
        a == Some(x) || first_phase(x),
{
    hide(held_on);
    reveal(olds_held);
    if a is Some && held_on(a->Some_0, y, t, w) {
        a->Some_0
    } else {
        choose|x: SpecKeyPhase| first_phase(x) && #[trigger] held_on(x, y, t, w)
    }
}

proof fn lemma_timed_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<TlsCall>, b: Seq<TlsCall>, x: SpecKeyPhase, y: SpecKeyPhase, w: u64, at: int)
    requires
        timed_from(h, a, x, w, at),
        h.is_prefix_of(h2),
        log_ext(a, b),
        y.gen == x.gen && y.prev_until == x.prev_until,
    ensures
        timed_from(h2, b, y, w, at),
{
    assert(h2[at] == h[at]);
    let pn = choose|pn: u64| #[trigger] came_as(a, ev_data(h[at]), x.gen, pn);
    quictls::api_spec::qs_taken::lemma_came_ext(a, b, ev_data(h[at]), x.gen, pn);
}

/// The timer's.
proof fn lemma_olds_due(h: Seq<Ev>, p: SpecQuicServer, q: SpecQuicServer, t: u64)
    requires
        slot_olds(h, p, t),
        q.kp is None || p.kp is Some && q.kp == Some(kp_timeout_next(p.kp->Some_0, t)),
        q.log == p.log,
    ensures
        slot_olds(h, q, t),
{
    reveal(slot_olds);
    if q.kp is Some && q.kp->Some_0.gen > 0 {
        let (x, y) = (p.kp->Some_0, q.kp->Some_0);
        if x.first_rx is Some {
            let at = choose|at: int| #[trigger] timed_from(h, p.log, x, least_pto(p.log), at);
            assert(timed_from(h, q.log, y, least_pto(q.log), at));
        }
    }
}

/// Nothing done, later or not.
proof fn lemma_olds_later(h: Seq<Ev>, h2: Seq<Ev>, q: SpecQuicServer, t: u64, t2: u64)
    requires
        slot_olds(h, q, t),
        h.is_prefix_of(h2),
        t <= t2,
    ensures
        slot_olds(h2, q, t2),
{
    reveal(slot_olds);
    if q.kp is Some && q.kp->Some_0.first_rx is Some && q.kp->Some_0.gen > 0 {
        let x = q.kp->Some_0;
        let at = choose|at: int| #[trigger] timed_from(h, q.log, x, least_pto(q.log), at);
        quictls::api_spec::qs_held::lemma_ext_refl(q.log);
        lemma_timed_on(h, h2, q.log, q.log, x, x, least_pto(q.log), at);
    }
}

// ---- one unit ------------------------------------------------------------------------------------------------------------

/// What a unit at the time `t` does to a connection it does not send for.
pub open spec fn olds_went(p: SpecQuicServer, q: SpecQuicServer, t: u64) -> bool {
    ||| olds_held(p.kp, q.kp, t, least_pto(q.log)) && (params_known(q.log) || first_kept(p.kp, q.kp))
    ||| (q.kp is None || p.kp is Some && q.kp == Some(kp_timeout_next(p.kp->Some_0, t))) && q.log == p.log
}

/// Whether the connection opens 1-RTT packets, and then by what it times the old keys.
proof fn lemma_well_here(s: SpecServer, c: ConnId)
    requires
        crate::dropped::slots_sound(s),
        ran_ok(s.slots[c].q.log, s.slots[c].q.tls),
        s.slots.contains_key(c),
    ensures
        s.slots[c].q.keys.len() == 3,
        opens_1rtt(s.slots[c].q.h3s.conn) ==> timed_well(s.slots[c].q),
{
    hide(timed_well);
    reveal(crate::dropped::slots_sound);
    reveal(crate::dropped::slot_sound);
    if opens_1rtt(s.slots[c].q.h3s.conn) {
        lemma_well(s.slots[c].q);
    }
}

/// A datagram that reaches the connection.
#[verifier::spinoff_prover]
proof fn lemma_deliver_olds(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        delivered(old, c, d, from, now, rnd, new),
        crate::dropped::slots_sound(old),
        ran_ok(old.slots[c].q.log, old.slots[c].q.tls),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        olds_held(old.slots[c].q.kp, new.slots[c].q.kp, now, least_pto(new.slots[c].q.log)),
        params_known(new.slots[c].q.log) || first_kept(old.slots[c].q.kp, new.slots[c].q.kp),
{
    hide(least_pto);
    hide(params_known);
    hide(timed_well);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
    lemma_well_here(old, c);
    lemma_least_receive(p, d, path, now, rnd, q, ev);
    lemma_least_held(p.kp, q.kp, now, q.log);
}

/// One that does not leaves it as it was, but for a Stateless Reset.
#[verifier::spinoff_prover]
proof fn lemma_dgram_past(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)),
    ensures
        olds_kept(old.slots[c].q, new.slots[c].q),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match route_spec(old.route, d) {
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
            lemma_olds_others(p, q);
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_olds(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        crate::dropped::slots_sound(old),
        ran_ok(old.slots[c].q.log, old.slots[c].q.tls),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        olds_held(old.slots[c].q.kp, new.slots[c].q.kp, now, least_pto(new.slots[c].q.log)),
        params_known(new.slots[c].q.log) || first_kept(old.slots[c].q.kp, new.slots[c].q.kp),
{
    hide(dispatch_ok);
    hide(delivered);
    if route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new) {
        lemma_deliver_olds(old, c, d, from, now, rnd, new);
    } else {
        lemma_dgram_past(old, d, from, now, rnd, new, c);
        lemma_olds_kept(old.slots[c].q, new.slots[c].q, now, least_pto(new.slots[c].q.log));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_olds(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        ran_ok(old.slots[c].q.log, old.slots[c].q.tls),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u matches Unit::Transmit { slot, .. } && slot == c),
    ensures
        olds_went(old.slots[c].q, new.slots[c].q, old.last_now),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (t, w) = (old.last_now, least_pto(q.log));
    lemma_olds_kept(p, p, t, w);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_olds(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_olds_timeout(p, now, rnd.conn, q, ev);
                assert(q.log == p.log) by {
                    reveal(timeout_step);
                }
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_least_pump(p, now, rnd, q, ev, prog);
                lemma_least_held(p.kp, q.kp, t, q.log);
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
        },
        Unit::Slot { c: e } => {
            if e == c {
                lemma_olds_call(p, q);
                lemma_olds_kept(p, q, t, w);
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                lemma_olds_others(p, q);
                lemma_olds_kept(p, q, t, w);
            }
        },
        _ => {},
    }
}

/// The shell's own calls.
proof fn lemma_olds_call(p: SpecQuicServer, q: SpecQuicServer)
    requires
        shell_moved(p, q),
    ensures
        olds_kept(p, q),
{
    lemma_olds_others(p, q);
    if shell_answered(p, q) {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(p, id, resp, fin, q, ev, r);
        assert(respond_step(p, id, resp, fin, q, ev, r));
    }
}

/// A transmit unit, up to its `m`th state.
#[verifier::spinoff_prover]
proof fn lemma_chain_olds(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m < chain.len(),
    ensures
        olds_held(old.slots[c].q.kp, chain[m].kp, now, least_pto(old.slots[c].q.log)),
        first_kept(old.slots[c].q.kp, chain[m].kp),
        chain[m].log == old.slots[c].q.log,
    decreases m,
{
    let w = least_pto(old.slots[c].q.log);
    let k = new.hist.len() - old.hist.len();
    if m == 0 {
        lemma_olds_kept(old.slots[c].q, chain[0], now, w);
    } else {
        lemma_chain_olds(old, c, now, new, chain, paths, m - 1);
        let (p, q) = (chain[m - 1], chain[m]);
        if m - 1 < k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, m - 1));
            let out = ev_data(new.hist[old.hist.len() + m - 1]);
            lemma_olds_transmit(p, now, q, Some(paths[m - 1]), out, w);
            lemma_first_transmit(p, now, q, Some(paths[m - 1]), out);
            lemma_transmit_went(p, now, q, Some(paths[m - 1]), out);
        } else if q != p {
            lemma_olds_transmit(p, now, q, None, Seq::empty(), w);
            lemma_first_transmit(p, now, q, None, Seq::empty());
            lemma_transmit_went(p, now, q, None, Seq::empty());
        } else {
            lemma_olds_kept(p, q, now, w);
        }
        lemma_olds_trans(old.slots[c].q.kp, p.kp, q.kp, now, w);
    }
}

/// A datagram taken up adds itself to the history, and what is sent at once.
#[verifier::spinoff_prover]
proof fn lemma_dgram_come(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: int)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.hist.len() <= at < new.hist.len(),
        new.hist[at] is Recv,
    ensures
        ev_now(new.hist[at]) == now,
{
    hide(initial_ok);
    hide(delivered);
    let r = Ev::Recv { now, from, bytes: d };
    let h = old.hist.push(r);
    if route_spec(old.route, d) is NewInitial {
        crate::master_proof::lemma_initial_hist(old, d, from, now, rnd, new);
    }
    assert(crate::master_proof::one_answer(h, new.hist, now));
    assert(h[old.hist.len() as int] == r);
    if at == old.hist.len() && new.hist != h {
        assert(new.hist.take(h.len() as int)[at] == new.hist[at]);
    }
}

/// What came by the clock.
#[verifier::spinoff_prover]
proof fn lemma_unit_come(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        come_by(old.hist, old.last_now),
    ensures
        old.last_now <= new.last_now,
        u is Observe || new.last_now == old.last_now,
        come_by(new.hist, new.last_now),
{
    hide(dispatch_ok);
    let (h, h2) = (old.hist, new.hist);
    let _ = crate::compose::lemma_units_frame(old, u, new);
    assert forall|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv implies ev_now(h2[at]) <= new.last_now by {
        if at < h.len() {
            assert(h2[at] == h[at]);
        } else {
            match u {
                Unit::Datagram { d, from, now, rnd } => lemma_dgram_come(old, d, from, now, rnd, new, at),
                Unit::Transmit { slot, now } => {
                    let (chain, paths) = lemma_chain_is(old, slot, now, new);
                    assert(sent_at(h2, h.len() as int, old.slots[slot], now, paths, chain, at - h.len()));
                },
                _ => {},
            }
        }
    }
}

// ---- over the run --------------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_slot_next(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        olds_told(old),
        come_by(new.hist, new.last_now),
        old.last_now <= new.last_now,
        u is Observe || new.last_now == old.last_now,
        sends_told(old, w),
        sends_told(new, w2),
        slots_led(old, w),
        slots_led(new, w2),
        w.who.dom() == old.slots.dom(),
        w2.who.dom() == new.slots.dom(),
        new.slots.contains_key(c),
    ensures
        slot_olds(new.hist, new.slots[c].q, new.last_now),
{
    reveal(slots_led);
    let q = new.slots[c].q;
    assert(w2.who.dom().contains(c));
    assert(early_told(new.hist, w2.ls[w2.who[c]].acts, q));
    assert(all_rx_came(new.hist, q.log, kp_rx(q.kp))) by {
        reveal(early_told);
    }
    if !old.slots.contains_key(c) {
        lemma_olds_born(old, u, new, c);
        return;
    }
    let p = old.slots[c].q;
    let t = old.last_now;
    assert(slot_olds(old.hist, p, t) && come_by(old.hist, t)) by {
        reveal(olds_told);
    }
    assert(w.who.dom().contains(c));
    assert(gens_told(old.hist, w.ls[w.who[c]].acts, p));
    assert(ran_ok(p.log, p.tls) && ran_ok(q.log, q.tls)) by {
        reveal(heard_ok);
    }
    if u is Observe {
        assert(q == p);
        lemma_olds_later(old.hist, new.hist, p, t, new.last_now);
    } else if u matches Unit::Transmit { slot, .. } && slot == c {
        let now = u->Transmit_now;
        let (chain, paths) = lemma_chain_is(old, c, now, new);
        lemma_chain_olds(old, c, now, new, chain, paths, chain.len() - 1);
        quictls::api_spec::qs_held::lemma_ext_refl(p.log);
        lemma_olds_on(old.hist, new.hist, p, q, t);
    } else {
        lemma_unit_olds(old, u, new, c);
        if olds_held(p.kp, q.kp, t, least_pto(q.log)) && (params_known(q.log) || first_kept(p.kp, q.kp)) {
            assert(stash_told(old.hist, w.owner, w.who[c], old.slots[c])) by {
                reveal(heard_ok);
            }
            let d = lemma_slot_went(old, u, new, c, w);
            assert(log_ext(p.log, q.log)) by {
                reveal(gens_told);
                reveal(kp_went);
            }
            lemma_olds_on(old.hist, new.hist, p, q, t);
        } else {
            lemma_olds_due(old.hist, p, q, t);
            lemma_olds_later(old.hist, new.hist, q, t, t);
        }
    }
}

/// A connection just accepted is in its first key phase.
proof fn lemma_olds_born(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        slot_olds(new.hist, new.slots[c].q, new.last_now),
{
    reveal(slot_olds);
    let q = new.slots[c].q;
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    if q.kp is Some {
        lemma_accept_gens(d, 0, now, r, tp, q, ev);
    }
}

/// At every view of a run.
pub proof fn lemma_olds_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        olds_told(run[k]),
    decreases k,
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    if k == 0 {
        reveal(olds_told);
        let h0 = run[0].hist;
        assert(h0.len() == 1 && h0[0] is Start);
        return;
    }
    let i = k - 1;
    lemma_olds_upto(h, cfg, run, units, i);
    let (old, u, new) = (run[i], units[i], run[k]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
    assert(unit_ok(old, u, run[i + 1]) && unit_turn(old, u));
    lemma_led_step(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(sends_told(old, w) && sends_told(new, w2)) by {
        reveal(led_at);
    }
    lemma_slots_upto(h, cfg, run, units, i);
    lemma_slots_upto(h, cfg, run, units, k);
    assert(come_by(old.hist, old.last_now)) by {
        reveal(olds_told);
    }
    lemma_unit_come(old, u, new);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies slot_olds(new.hist, new.slots[c].q, new.last_now) by {
        lemma_slot_next(old, u, new, w, w2, c);
    }
    reveal(olds_told);
}

} // verus!
