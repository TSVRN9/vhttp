//! The clock reads of a connection that has ended (`master::shuts`): it closed in the middle of a packet, so what an ACK frame behind the reason decided
//! is not done. At each such read the acts show a reason to close (`over_why.rs`), or its timer ran out when everything decided was done (`settling.rs`),
//! which it stays. Of a client that stays at one address; what the acts do not say plainly is named (`went_silent`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::{lemma_blind_closed, lemma_blind_works, lemma_retire_blind};
use crate::blind_rest::{alike, lemma_cut, lemma_known};
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::h3_told::{is_said, lemma_moved, said_on};
use crate::heard::is_rx;
use crate::home_rtt::{lemma_stayed_back, stayed, tps_as};
use crate::home_unit::acts_as;
use crate::idled::lemma_log_unmoved;
#[cfg(verus_keep_ghost)]
use crate::home_full::{goes_on, lemma_on_woven, puts_all, steps_all};
#[cfg(verus_keep_ghost)]
use crate::judged_run::{ends_here, lemma_ends_shape, lemma_put_shape};
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::over::over_since;
use crate::over_why::*;
use crate::plain::{all_plain, lemma_plain_upto};
use crate::recs::*;
use crate::sent_shut::no_more;
use crate::settling::lemma_home_settled;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::datagram::PathId;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// The connection may have ended with nothing said of it: the last packet told us to retire the client's connection IDs, a datagram before `h[at]`
/// ends in a token of the client's, or a space has no number left.
#[verifier::opaque]
pub open spec fn went_silent(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    ||| told_retire(a)
    ||| token_came(h, a, at)
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
}

/// A clock read after the acts `a` of life `l`.
#[verifier::opaque]
pub open spec fn tick_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    ||| settled(h, cfg, l, a)
    ||| ending(h, cfg, l, a)
    ||| went_silent(h, a, at)
    ||| shut_for(h, cfg, l, a)
}

/// It had closed for a reason, and does no more of an open connection.
#[verifier::opaque]
pub open spec fn shut_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    !works_on(l.acts, a.len() as int) && exists|m: int| #[trigger] shut_from(h, cfg, l, a, m)
}

/// Of the clock reads among the acts `a`.
#[verifier::opaque]
pub open spec fn ticks_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < a.len() ==> ((#[trigger] a[n]) matches Act::Tick { at } ==> tick_fine(h, cfg, l, a.take(n), at))
}

/// Of the life of a client that stays at one address.
#[verifier::opaque]
pub open spec fn ticks_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|x: Addr| #[trigger] one_address(h, l, x) ==> ticks_fine(h, cfg, l, l.acts)
}

// =====================================================================================================================
// What is settled stays so
// =====================================================================================================================

/// An act of a connection that is over: a clock read, or what HTTP/3 reads or answers.
pub open spec fn idle_act(x: Act) -> bool {
    !is_rx(x) && !(x is Sent) && !is_rec(x)
}

#[verifier::spinoff_prover]
proof fn lemma_settled_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        settled(h, cfg, l, a),
        idle_act(x),
    ensures
        settled(h, cfg, l, a.push(x)),
{
    hide(tls::server::spec_on_crypto);
    let b = a.push(x);
    assert(b.drop_last() =~= a && b.last() == x);
    assert(pkts(h, b) =~= pkts(h, a));
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, a));
    assert forall|i: int| 0 <= i < pkts(h, b).len() && #[trigger] pkts(h, b)[i].counts && outstanding(h, cfg, l, b, pkts(h, b)[i]) implies fated(
        h,
        cfg,
        l,
        b,
        pkts(h, b)[i],
    ) is None by {
        let y = pkts(h, a)[i];
        assert(!is_acked(a, y.k, y.pn)) by {
            if is_acked(a, y.k, y.pn) {
                let v = choose|v: int| 0 <= v < a.len() && #[trigger] a[v] == (Act::Acked { k: y.k, pn: y.pn });
                assert(b[v] == a[v]);
            }
        }
        assert(!is_lost(a, y.k, y.pn)) by {
            if is_lost(a, y.k, y.pn) {
                let v = choose|v: int| 0 <= v < a.len() && (#[trigger] a[v] matches Act::Lost { k: k2, pn: n, .. } && k2 == y.k && n == y.pn);
                assert(b[v] == a[v]);
            }
        }
        assert(!discarded(h, cfg, l, a, y.k)) by {
            if discarded(h, cfg, l, a, y.k) && y.k is Initial {
                let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Opened { p, .. } && p.kind is Handshake);
                assert(b[v] == a[v]);
            }
        }
        assert(outstanding(h, cfg, l, a, y));
        assert(fated(h, cfg, l, b, y) == fated(h, cfg, l, a, y));
    }
}

proof fn lemma_settled_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Act>)
    requires
        settled(h, cfg, l, a),
        forall|i: int| 0 <= i < xs.len() ==> idle_act(#[trigger] xs[i]),
    ensures
        settled(h, cfg, l, put_all(a, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies idle_act(#[trigger] ys[i]) by {
            assert(ys[i] == xs[i]);
        }
        lemma_settled_put(h, cfg, l, a, ys);
        assert(idle_act(xs[xs.len() - 1]));
        lemma_settled_push(h, cfg, l, put_all(a, ys), xs.last());
    }
}

// =====================================================================================================================
// A connection that a timer closed for good
// =====================================================================================================================

/// The acts of life `j` over unit `i`, its connection not open after it.
#[verifier::spinoff_prover]
proof fn lemma_whole_put(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (w, w2, j) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c]);
            &&& 0 <= j < w.ls.len() && j < w2.ls.len()
            &&& w.ls[j].acts.is_prefix_of(w2.ls[j].acts)
            &&& !(units[i] is Transmit && ending_unit(run[i], run[i + 1], c)) ==> whole_of(run, units, i + 1)[j] == put_all(whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
    let j = w.who[c];
    assert(life_grows(w.ls[j], w2.ls[j]));
    assert(led(w2, j) && leader(w2, j) == c) by {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
    }
    reveal(whole_next);
}

/// A closed connection sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_closed_mute(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        no_more(old.slots[c].q),
    ensures
        new.hist.len() == old.hist.len(),
{
    if new.hist.len() > old.hist.len() {
        let (chain, paths) = choose|chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, 0));
        crate::sent_shut::lemma_poll_shut(chain[0], now, chain[1], paths[0], ev_data(new.hist[old.hist.len() as int]));
    }
}

/// ... so a transmit unit gives its life no act.
#[verifier::spinoff_prover]
proof fn lemma_idle_transmit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        led_of(run, units, i).0.who.contains_key(c),
        no_more(run[i].slots[c].q),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            led_of(run, units, i + 1).0.ls[j].acts == led_of(run, units, i).0.ls[j].acts
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_led_heard(h, cfg, run, units, i);
    let j = w.who[c];
    crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
    if u->Transmit_slot == c {
        lemma_led_step(h, cfg, run, units, i);
        assert(sent_ok(old, c, u->Transmit_now, new));
        lemma_closed_mute(old, c, u->Transmit_now, new);
        let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, 0, crate::sealed::unit_gens(old, c, u->Transmit_now, new));
        assert(w2.ls[j].acts == w.ls[j].acts + xs) by {
            reveal(led_next);
            reveal(acts_next);
            reveal(moved_next);
        }
        assert(w.ls[j].acts + xs =~= w.ls[j].acts);
    }
}

/// Such a unit that is no transmit sends nothing and takes in no datagram.
#[verifier::spinoff_prover]
proof fn lemma_idle_other(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        led_of(run, units, i + 1).0.who[c] == j,
        no_more(run[i].slots[c].q) || times_out(run[i], units[i], run[i + 1], c),
    ensures
        ({
            let (a, b) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
            forall|v: int| a.len() <= v < b.len() ==> !is_rx(#[trigger] b[v]) && !(b[v] is Sent)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    assert(life_grows(w.ls[j], w2.ls[j]));
    assert(old.slots.dom().contains(c));
    crate::judged_run::lemma_unit_grew(h, old, u, new, w, w2, j);
    assert forall|v: int| a.len() <= v < b.len() implies !((#[trigger] b[v]) is Sent) by {
        reveal(unsent);
    }
    if times_out(old, u, new, c) {
        lemma_timer_idle(h, cfg, run, units, i, c, j);
    } else {
        lemma_over_idle(h, cfg, run, units, ls, i, c, j);
    }
}

/// ... none of them loss recovery's: the lives of the run are without it.
#[verifier::spinoff_prover]
proof fn lemma_idle_plain(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
    ensures
        ({
            let (w, w2, j) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c]);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            forall|v: int| 0 <= v < xs.len() ==> !is_rec(#[trigger] xs[v])
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    assert(life_grows(w.ls[j], w2.ls[j]));
    let xs = b.skip(a.len() as int);
    lemma_plain_upto(h, cfg, run, units, i + 1);
    assert forall|v: int| 0 <= v < xs.len() implies !is_rec(#[trigger] xs[v]) by {
        reveal(all_plain);
        assert(plain_acts(w2.ls[j].acts));
        reveal(plain_acts);
        assert(xs[v] == b[a.len() + v]);
    }
}

/// What none of the acts past `a` is, none of those the unit added is.
proof fn lemma_idle_tail(a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() <= b.len(),
        forall|v: int| a.len() <= v < b.len() ==> !is_rx(#[trigger] b[v]) && !(b[v] is Sent),
    ensures
        forall|v: int| 0 <= v < b.skip(a.len() as int).len() ==> !is_rx(#[trigger] b.skip(a.len() as int)[v]) && !(b.skip(a.len() as int)[v] is Sent),
{
    let xs = b.skip(a.len() as int);
    assert forall|v: int| 0 <= v < xs.len() implies !is_rx(#[trigger] xs[v]) && !(xs[v] is Sent) by {
        assert(xs[v] == b[a.len() + v]);
    }
}

/// Unit `i` of a connection that was closed for good, or that it closed so by a timer: its acts.
#[verifier::spinoff_prover]
proof fn lemma_idle_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        no_more(run[i].slots[c].q) || times_out(run[i], units[i], run[i + 1], c),
    ensures
        ({
            let (w, w2, j) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c]);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            forall|v: int| 0 <= v < xs.len() ==> idle_act(#[trigger] xs[v])
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    assert(life_grows(w.ls[j], w2.ls[j]));
    let xs = b.skip(a.len() as int);
    lemma_idle_plain(h, cfg, run, units, i, c);
    assert(old.slots.dom().contains(c));
    if u is Transmit {
        lemma_idle_transmit(h, cfg, run, units, i, c);
        assert(xs.len() == 0);
    } else {
        lemma_idle_other(h, cfg, run, units, ls, i, c, j);
        lemma_idle_tail(a, b);
    }
}

/// What none of the acts past `a` hears, at its place among them all.
proof fn lemma_skip_unheard(a: Seq<Act>, b: Seq<Act>)
    requires
        forall|v: int| 0 <= v < b.skip(a.len() as int).len() ==> !is_rx(#[trigger] b.skip(a.len() as int)[v]),
    ensures
        forall|v: int| a.len() <= v < b.len() ==> !is_rx(#[trigger] b[v]),
{
    assert forall|v: int| a.len() <= v < b.len() implies !is_rx(#[trigger] b[v]) by {
        assert(b.skip(a.len() as int)[v - a.len()] == b[v]);
    }
}

/// Of the worlds alone: a timer adds no act that hears.
#[verifier::spinoff_prover]
proof fn lemma_timer_unheard(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        u is Timer,
        world_ok(old, w),
        unit_ok(old, u, new),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        ({
            let j = w.who[c];
            let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
            forall|v: int| a.len() <= v < b.len() ==> !is_rx(#[trigger] b[v])
        }),
{
    assert(!crate::home_unit::hears(old, u, new, c)) by {
        reveal(crate::home_unit::hears);
    }
    crate::home_unit::lemma_more_quiet(old, u, new, w, w2, c);
    let j = w.who[c];
    lemma_skip_unheard(w.ls[j].acts, w2.ls[j].acts);
}

/// The timer's unit.
#[verifier::spinoff_prover]
proof fn lemma_timer_idle(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int)
    requires
        led_of(run, units, i).0.who[c] == j,
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        times_out(run[i], units[i], run[i + 1], c),
    ensures
        forall|v: int| led_of(run, units, i).0.ls[j].acts.len() <= v < led_of(run, units, i + 1).0.ls[j].acts.len() ==> !is_rx(#[trigger] led_of(run, units, i + 1).0.ls[j].acts[v]),
{
    hide(server_ok_run);
    hide(unit_ok);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    // (rlimit) only these of what the step's lemmas say.
    assert(world_ok(old, w) && unit_ok(old, u, new)) by {
        lemma_led_heard(h, cfg, run, units, i);
        lemma_led_step(h, cfg, run, units, i);
    }
    assert(!crate::home_unit::hears(old, u, new, c)) by {
        reveal(crate::home_unit::hears);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_timer_unheard(old, u, new, w, w2, c);
    let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
    assert forall|v: int| a.len() <= v < b.len() implies !is_rx(#[trigger] b[v]) by {}
    assert(w.who[c] == j);
}

/// A unit after its end.
#[verifier::spinoff_prover]
proof fn lemma_over_idle(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        j < led_of(run, units, i + 1).0.ls.len(),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        forall|v: int| led_of(run, units, i).0.ls[j].acts.len() <= v < led_of(run, units, i + 1).0.ls[j].acts.len() ==> !is_rx(#[trigger] led_of(run, units, i + 1).0.ls[j].acts[v]),
{
    hide(server_ok_run);
    crate::over::lemma_over(h, cfg, run, units, ls, i, c, j);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, i + 1, j);
    let (a, b) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
    assert forall|v: int| a.len() <= v < b.len() implies !is_rx(#[trigger] b[v]) by {
        assert(b[v] == ls[j].acts.take(b.len() as int)[v]);
        assert(!is_rx(ls[j].acts[v]));
    }
}

/// It is settled at view `k` if it was when unit `m`'s timer closed it.
#[verifier::spinoff_prover]
proof fn lemma_timed_settled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, l: Life, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        settled(h, cfg, l, whole_of(run, units, m)[led_of(run, units, m).0.who[c]]),
    ensures
        no_more(run[k].slots[c].q),
        settled(h, cfg, l, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
    decreases k,
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let i = k - 1;
    if m < i {
        assert(stays(run, c, m, i));
        lemma_timed_settled(h, cfg, run, units, ls, l, m, i, c);
        assert(crate::closes::close_kept(run[i], run[i + 1], c)) by {
            reveal(server_ok_run);
            reveal(crate::closes::closes_ok);
        }
        assert(run[i].slots.contains_key(c) && run[k].slots.contains_key(c));
    }
    assert(stays(run, c, i, k));
    lemma_who_back(h, cfg, run, units, i, k, c);
    lemma_whole_put(h, cfg, run, units, i, c);
    lemma_idle_unit(h, cfg, run, units, ls, i, c);
    let j = led_of(run, units, i).0.who[c];
    lemma_settled_put(h, cfg, l, whole_of(run, units, i)[j], led_of(run, units, k).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int));
}

// =====================================================================================================================
// The reasons, in the life with loss recovery's acts
// =====================================================================================================================

/// `a` are first acts of the life `l`, and `b` the same with loss recovery's among them, of `m`.
pub open spec fn both_at(l: Life, m: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    same_life(l, m) && a.is_prefix_of(l.acts) && b.is_prefix_of(m.acts) && strip(a) == strip(b)
}

proof fn lemma_both_start(l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        both_at(l, m, a, b),
    ensures
        starts(a) && starts(b) && starts(l.acts) && starts(m.acts),
        strip(l.acts) == strip(m.acts),
        m == (Life { acts: m.acts, ..l }),
{
    reveal(same_life);
    assert(a.len() > 0 ==> l.acts.take(a.len() as int)[0] == l.acts[0]);
    assert(b.len() > 0 ==> m.acts.take(b.len() as int)[0] == m.acts[0]);
}

/// Nor does an open connection's act follow `b`, if none follows `a`.
#[verifier::spinoff_prover]
proof fn lemma_quiet_both(l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        both_at(l, m, a, b),
        !works_on(l.acts, a.len() as int),
    ensures
        !works_on(m.acts, b.len() as int),
{
    lemma_both_start(l, m, a, b);
    if works_on(m.acts, b.len() as int) {
        assert(l.acts.take(a.len() as int) == a && m.acts.take(b.len() as int) == b);
        lemma_blind_works(l.acts, m.acts, a.len() as int, b.len() as int);
    }
}

/// It had a reason to close once it had done `a0`.
#[verifier::spinoff_prover]
proof fn lemma_reason_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a0: Seq<Act>, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        both_at(l, m, a, b),
        life_timed(h, l) && life_timed(h, m),
        a0.is_prefix_of(a),
        !works_on(a, a0.len() as int),
        !works_on(l.acts, a.len() as int),
        l.acts.len() > 0,
        crate::moved_over::reason_moves(h, cfg, l, m, a0),
    ensures
        tick_fine(h, cfg, m, b, at),
{
    lemma_quiet_both(l, m, a, b);
    lemma_both_start(l, m, a, b);
    assert(a.take(a0.len() as int) =~= a0);
    assert(b.is_prefix_of(m.acts) && crate::blind_rest::alike(l, m, a, b));
    let n = crate::moved_over::lemma_reason_carried(h, cfg, l, m, a, b, a0.len() as int);
    let (s, app, y) = choose|s: PacketKind, app: bool, y: u64| #[trigger] close_known(h, cfg, m, b.take(n), s, app, y);
    lemma_shut_fine(h, cfg, m, b, n, s, app, y, at);
}

proof fn lemma_shut_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, k: PacketKind, app: bool, c: u64, at: int)
    requires
        0 <= n <= a.len(),
        !works_on(a, n),
        close_known(h, cfg, l, a.take(n), k, app, c),
        !works_on(l.acts, a.len() as int),
    ensures
        tick_fine(h, cfg, l, a, at),
{
    assert(shut_for(h, cfg, l, a)) by {
        reveal(shut_for);
        assert(shut_from(h, cfg, l, a, n));
    }
    lemma_for_fine(h, cfg, l, a, at);
}

proof fn lemma_for_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        shut_for(h, cfg, l, a),
    ensures
        tick_fine(h, cfg, l, a, at),
{
    reveal(tick_fine);
}

/// Either end said that it closed.
#[verifier::spinoff_prover]
proof fn lemma_said_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        both_at(l, m, a, b),
        closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some,
    ensures
        tick_fine(h, cfg, m, b, at),
{
    lemma_both_start(l, m, a, b);
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_blind_closed(h, a);
    lemma_blind_closed(h, b);
    reveal(tick_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_silent_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        both_at(l, m, a, b),
        went_silent(h, a, at),
    ensures
        tick_fine(h, cfg, m, b, at),
{
    lemma_both_start(l, m, a, b);
    lemma_blind(h, a);
    lemma_blind(h, b);
    reveal(went_silent);
    if told_retire(a) {
        lemma_retire_blind(a, b);
    }
    reveal(tick_fine);
}

/// What the connection's logs say of it, by the acts.
#[verifier::spinoff_prover]
proof fn lemma_logs_silent(h: Seq<Ev>, a: Seq<Act>, at: int, c: quic::api_spec::conn_view::SpecConn)
    requires
        logs_as(h, a, c),
        0 <= at <= h.len(),
        token_end(h.take(at), c) || retire_end(c) || quic::api_spec::numbered::spent_all(c.out_log),
    ensures
        went_silent(h, a, at),
{
    reveal(went_silent);
    if token_end(h.take(at), c) {
        lemma_token_told(h, a, at, c);
    } else if retire_end(c) {
        reveal(logs_as);
        let rx = c.rx_log;
        let n = lemma_last_took(h, a, rx);
        let i = choose|i: int| 0 <= i < rx.last().p.frames.len() && quic::conn::retires(#[trigger] rx.last().p.frames[i]);
        assert(a[n]->Opened_p.frames[i] is NewConnectionId);
        assert(retires_at(a, n));
        assert(told_retire(a));
    } else {
        reveal(logs_as);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c);
        lemma_spent_acts(h, a, c.out_log);
    }
}

// =====================================================================================================================
// One view
// =====================================================================================================================

/// The run and its lives, `ls` without loss recovery's acts and `ms` with them; the client of life `j` stays at `x`.
#[verifier::opaque]
pub open spec fn ran_so(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int, x: Addr) -> bool {
    let n = units.len() as int;
    &&& run_told(h, cfg, run, units, ls) && one_clock(h)
    &&& 0 <= j < ls.len() && ls.len() == ms.len() && ms[j].acts == whole_of(run, units, n)[j]
    &&& same_life(ls[j], ms[j]) && life_timed(h, ls[j]) && life_timed(h, ms[j])
    &&& tps_as(led_of(run, units, n).0, ms) && led_of(run, units, n).0.ls == ls
    &&& stayed(h, led_of(run, units, n).0, j, x)
}

/// Life `j`, which slot `c` leads at view `k`, there.
#[verifier::spinoff_prover]
proof fn lemma_life_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        both_at(ls[j], ms[j], led_of(run, units, k).0.ls[j].acts, whole_of(run, units, k)[j]),
{
    hide(server_ok_run);
    reveal(ran_so);
    reveal(run_told);
    let n = units.len() as int;
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_wholes_upto(h, cfg, run, units, k, n);
    reveal(wholes);
}

/// A connection that ended after it had done `a0` by unit `m`.
#[verifier::spinoff_prover]
proof fn lemma_view_reason(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, m: int, k: int, c: ConnId, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= m <= k <= units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == j && led_of(run, units, k).0.who[c] == j,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        tick_fine(h, cfg, ms[j], whole_of(run, units, k)[j], run[k].hist.len() as int),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls) && run_told(h, cfg, run, units, ls) && one_clock(h) && life_timed(h, ls[j]) && life_timed(h, ms[j])) by {
        reveal(ran_so);
        reveal(run_told);
    }
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, k).0);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_shut_alone(run[m], w, c);
    lemma_quiet_since(h, cfg, run, units, m, k, j);
    let (a0, a) = (w.ls[j].acts, w2.ls[j].acts);
    assert(a0.is_prefix_of(a) && !works_on(a, a0.len() as int)) by {
        reveal(quiet_since);
    }
    lemma_life_there(h, cfg, run, units, ls, ms, k, j, x);
    lemma_over_quiet(h, cfg, run, units, ls, k, c, j);
    lemma_view_reason_moves(h, cfg, run, units, ls, ms, m, c, j, x);
    lemma_reason_fine(h, cfg, ls[j], ms[j], a0, a, whole_of(run, units, k)[j], run[k].hist.len() as int);
}

/// The reason a connection closing at view `m` had, which its whole life has too.
#[verifier::spinoff_prover]
proof fn lemma_view_reason_moves(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == j,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        ls[j].acts.len() > 0,
        crate::moved_over::reason_moves(h, cfg, ls[j], ms[j], led_of(run, units, m).0.ls[j].acts),
{
    assert(run_told(h, cfg, run, units, ls) && one_clock(h) && ms[j] == whole(run, units, ls)[j]) by {
        reveal(ran_so);
        reveal(same_life);
    }
    lemma_closing_reason(h, cfg, run, units, ls, m, c);
}

#[verifier::spinoff_prover]
proof fn lemma_closing_reason(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            &&& ls[j].acts.len() > 0
            &&& crate::moved_over::reason_moves(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, m).0.ls[j].acts)
        }),
{
    lemma_closing_len(h, cfg, run, units, ls, m, c);
    lemma_closing_end(h, cfg, run, units, ls, m, c);
    lemma_closing_moves(h, cfg, run, units, ls, m, c);
}

#[verifier::spinoff_prover]
proof fn lemma_closing_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
    ensures
        ls[led_of(run, units, m).0.who[c]].acts.len() > 0,
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let j = led_of(run, units, m).0.who[c];
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    crate::compose::lemma_run_cfg(h, cfg, run, units, m);
    lemma_led_heard(h, cfg, run, units, m);
    assert(run[m].slots.contains_key(c)) by {
        assert(led_of(run, units, m).0.who.dom().contains(c));
        assert(run[m].slots.dom().contains(c));
    }
    crate::excused_run::lemma_view_known(h, cfg, run, units, m, c);
    assert(led_of(run, units, m).0.ls[j].acts.len() > 0) by {
        reveal(crate::excused_run::view_known);
    }
    crate::received::lemma_lives_then(h, cfg, run, units, ls, m, j);
}

#[verifier::spinoff_prover]
proof fn lemma_closing_moves(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        ({
            let w = led_of(run, units, m).0;
            let j = w.who[c];
            exists|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, ls[j], w.ls[j].acts, whole(run, units, ls)[j], whole_of(run, units, m)[j],
                s, app, x)
        }),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            crate::moved_over::reason_moves(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, m).0.ls[j].acts)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls) && lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    let a0 = led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts;
    assert(a0.take(a0.len() as int) =~= a0);
    crate::shut_silent::lemma_moves_from(h, cfg, run, units, ls, m, c, a0, a0.len() as int);
}

#[verifier::spinoff_prover]
proof fn lemma_over_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        0 <= j < ls.len(),
        !works_on(ls[j].acts, led_of(run, units, k).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    crate::over::lemma_over(h, cfg, run, units, ls, k, c, j);
}

/// By its logs at view `m`; it did nothing of an open connection from there to view `k`.
#[verifier::spinoff_prover]
proof fn lemma_view_logs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, m: int, k: int, c: ConnId, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= m <= k <= units.len(),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == j && led_of(run, units, k).0.who[c] == j,
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let v = run[m].slots[c].q.h3s.conn;
            ||| m == k && (closed_sent(v) || retire_end(v) || quic::api_spec::numbered::spent_all(v.out_log))
            ||| peer_end(v) || token_end(run[m].hist, v)
        }),
    ensures
        tick_fine(h, cfg, ms[j], whole_of(run, units, k)[j], run[k].hist.len() as int),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && run_told(h, cfg, run, units, ls)) by {
        reveal(ran_so);
        reveal(run_told);
    }
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, k).0);
    let (v, l, z) = (run[m].slots[c].q.h3s.conn, ls[j], ms[j]);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_shut_alone(run[m], w, c);
    lemma_quiet_since(h, cfg, run, units, m, k, j);
    let (a0, a, b) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, k)[j]);
    assert(a0.is_prefix_of(a) && !works_on(a, a0.len() as int)) by {
        reveal(quiet_since);
    }
    lemma_in_quiet(h, a0, a);
    lemma_life_there(h, cfg, run, units, ls, ms, k, j, x);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::named::lemma_later(h, cfg, run, units, m, k);
    crate::client_reset::lemma_view_told(h, cfg, run, units, m, c);
    lemma_logs_as(h, run[m], w.ls[j], run[m].slots[c].q);
    let (at0, at) = (run[m].hist.len() as int, run[k].hist.len() as int);
    assert(run[m].hist =~= h.take(at0));
    if peer_end(v) {
        lemma_peer_told(h, a0, v);
        lemma_said_fine(h, cfg, l, z, a, b, at);
    } else if token_end(run[m].hist, v) {
        lemma_token_told(h, a0, at0, v);
        assert(token_came(h, a, at));
        assert(went_silent(h, a, at)) by {
            reveal(went_silent);
        }
        lemma_silent_fine(h, cfg, l, z, a, b, at);
    } else if closed_sent(v) {
        lemma_closed_told(h, a0, v);
        lemma_said_fine(h, cfg, l, z, a, b, at);
    } else {
        lemma_logs_silent(h, a0, at, v);
        lemma_silent_fine(h, cfg, l, z, a, b, at);
    }
}

/// Closed by a timer when it was open.
#[verifier::spinoff_prover]
proof fn lemma_view_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, m: int, k: int, c: ConnId, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, k).0.who[c] == j,
    ensures
        tick_fine(h, cfg, ms[j], whole_of(run, units, k)[j], run[k].hist.len() as int),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_told(h, cfg, run, units, ls)) by {
        reveal(ran_so);
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_stayed_there(h, cfg, run, units, ls, ms, m, j, x);
    lemma_home_settled(h, cfg, ms, run, units, m, c, x);
    lemma_timed_settled(h, cfg, run, units, ls, ms[j], m, k, c);
    reveal(tick_fine);
}

/// The client was at `x` at view `k` too.
#[verifier::spinoff_prover]
proof fn lemma_stayed_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        stayed(h, led_of(run, units, k).0, j, x),
        tps_as(led_of(run, units, k).0, ms),
{
    hide(server_ok_run);
    reveal(ran_so);
    reveal(run_told);
    crate::slept::lemma_stayed_at(h, cfg, run, units, ms, k, units.len() as int, j, x);
}

/// A clock read at view `k`, of the life that slot `c` leads there.
#[verifier::spinoff_prover]
proof fn lemma_view_fine(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
    ensures
        tick_fine(h, cfg, ms[j], whole_of(run, units, k)[j], run[k].hist.len() as int),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_told(h, cfg, run, units, ls)) by {
        reveal(ran_so);
        reveal(run_told);
    }
    lemma_led_heard(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c) && 0 <= j < led_of(run, units, k).0.ls.len()) by {
        assert(led_of(run, units, k).0.who.dom().contains(c));
    }
    let v = run[k].slots[c].q.h3s.conn;
    if v.v_phase_spec() is Open {
        lemma_stayed_there(h, cfg, run, units, ls, ms, k, j, x);
        lemma_home_settled(h, cfg, ms, run, units, k, c, x);
        reveal(tick_fine);
        return;
    }
    let y = since(run, units, k, c);
    lemma_state(h, cfg, run, units, ls, k, c);
    if v.v_phase_spec() is Closing {
        lemma_view_reason(h, cfg, run, units, ls, ms, k, k, c, j, x);
    } else if closed_sent(v) || peer_end(v) || token_end(run[k].hist, v) || retire_end(v) || quic::api_spec::numbered::spent_all(v.out_log) {
        lemma_view_logs(h, cfg, run, units, ls, ms, k, k, c, j, x);
    } else if y.held {
        let m = choose|m: int| 0 <= m < k && stays(run, c, m, k) && #[trigger] holds_back(run[m], units[m], c);
        lemma_who_back(h, cfg, run, units, m, k, c);
        lemma_view_reason(h, cfg, run, units, ls, ms, m, k, c, j, x);
    } else if y.timed {
        let m = choose|m: int| 0 <= m < k && stays(run, c, m, k) && #[trigger] times_out(run[m], units[m], run[m + 1], c);
        lemma_who_back(h, cfg, run, units, m, k, c);
        let p = run[m].slots[c].q.h3s.conn.v_phase_spec();
        if p is Open {
            lemma_view_timed(h, cfg, run, units, ls, ms, m, k, c, j, x);
        } else if p is Closing {
            lemma_view_reason(h, cfg, run, units, ls, ms, m, k, c, j, x);
        } else {
            lemma_state(h, cfg, run, units, ls, m, c);
            lemma_view_logs(h, cfg, run, units, ls, ms, m, k, c, j, x);
        }
    } else {
        // the clock is never at its last value
        lemma_clock_short(h, cfg, run, units, ls, k);
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

proof fn lemma_fine_take(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        ticks_fine(h, cfg, l, a),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Tick),
    ensures
        ticks_fine(h, cfg, l, b),
{
    reveal(ticks_fine);
    assert forall|n: int| 0 <= n < b.len() implies ((#[trigger] b[n]) matches Act::Tick { at } ==> tick_fine(h, cfg, l, b.take(n), at)) by {
        if n < a.len() {
            assert(b[n] == b.take(a.len() as int)[n]);
            assert(b.take(n) =~= a.take(n));
        }
    }
}

/// What a unit does to a life but the clock's reading: no `Tick`.
#[verifier::spinoff_prover]
proof fn lemma_put_ticks(b: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Tick),
    ensures
        b.is_prefix_of(put_all(b, xs)),
        forall|i: int| b.len() <= i < put_all(b, xs).len() ==> !((#[trigger] put_all(b, xs)[i]) is Tick),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(b.take(b.len() as int) =~= b);
    } else {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]) is Tick) by {
            assert(ys[i] == xs[i]);
        }
        lemma_put_ticks(b, ys);
        let c = put_all(b, ys);
        assert(!(xs[xs.len() - 1] is Tick));
        assert(put_all(b, xs).take(b.len() as int) =~= c.take(b.len() as int));
        assert forall|i: int| b.len() <= i < put_all(b, xs).len() implies !((#[trigger] put_all(b, xs)[i]) is Tick) by {
            if i < c.len() {
                assert(put_all(b, xs)[i] == c[i]);
            }
        }
    }
}

/// No clock read is among `xs`.
#[verifier::opaque]
pub open spec fn tickless(xs: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Tick)
}

/// A unit that is no clock read gives no life a `Tick`.
#[verifier::spinoff_prover]
proof fn lemma_no_tick(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        !(u is Observe && u->e is Clock),
        0 <= j < moved_next(old, u, new, w).ls.len(),
    ensures
        j < w.ls.len() ==> w.ls[j].acts.len() <= moved_next(old, u, new, w).ls[j].acts.len(),
        forall|i: int| (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }) <= i < moved_next(old, u, new, w).ls[j].acts.len() ==> !((
        #[trigger] moved_next(old, u, new, w).ls[j].acts[i]) is Tick),
{
    reveal(moved_next);
    let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
    assert forall|c: ConnId| old.slots.contains_key(c) implies w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    match u {
        Unit::Datagram { d, from, now, rnd } => match crate::theorem::shell_route(old, d, from) {
            SpecRoute::Existing(c) => if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
                let (x, y) = (old.slots[c].q.log, new.slots[c].q.log);
                lemma_log_unmoved(y, x.len() as int, y.len() as int, n, r, w.ls[w.who[c]].acts.len());
            },
            SpecRoute::NewInitial => if new.slots != old.slots {
                let q = new.slots[new_slot(old, new)].q;
                lemma_log_unmoved(q.log, 1, q.log.len() as int, n, r, 0);
            },
            _ => {},
        },
        Unit::Pump { .. } => {
            let c = pumped(old, u, new).0;
            crate::fed_once::lemma_pumped(old, u, new);
            let (x, y) = (old.slots[c].q.log, new.slots[c].q.log);
            lemma_log_unmoved(y, x.len() as int, y.len() as int, stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), r, w.ls[w.who[c]].acts.len());
        },
        _ => {},
    }
}

/// The acts of life `j` over unit `i` that is no clock read's, or a clock read once it was over: no `Tick`. With `true`, it is one.
#[verifier::spinoff_prover]
proof fn lemma_unit_ticks(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int) -> (y: bool)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let xs = w2.ls[j].acts.skip(if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 });
            if y {
                j < w.ls.len() && led(w, j) && xs == seq![Act::Tick { at: run[i].hist.len() as int }]
            } else {
                tickless(xs)
            }
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && unit_ok(old, u, new) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    let v = acts_next(old, u, new, w);
    assert(acts_as(w2, v)) by {
        reveal(led_next);
    }
    let xs = w2.ls[j].acts.skip(if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 });
    if u is Observe && u->e is Clock {
        let t = Act::Tick { at: old.hist.len() as int };
        assert(v == tick_next(old, w)) by {
            reveal(acts_next);
            reveal(moved_next);
        }
        if over(w.ls[j]) {
            assert(xs.len() == 0);
            reveal(tickless);
            false
        } else {
            assert(w2.ls[j].acts == w.ls[j].acts + seq![t]);
            assert(xs =~= seq![t]);
            true
        }
    } else {
        lemma_moved(old, u, new, w);
        lemma_no_tick(old, u, new, w, j);
        let m = moved_next(old, u, new, w).ls[j];
        assert(said_on(m, v.ls[j]));
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]) is Tick) by {
            let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
            assert(xs[i] == v.ls[j].acts[n + i]);
            if n + i < m.acts.len() {
                assert(v.ls[j].acts.take(m.acts.len() as int)[n + i] == m.acts[n + i]);
            } else {
                assert(is_said(v.ls[j].acts[n + i]));
            }
        }
        reveal(tickless);
        false
    }
}

proof fn lemma_settled_ticks(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        crate::settling::all_settled(h, cfg, l, a),
    ensures
        ticks_fine(h, cfg, l, a),
{
    reveal(crate::settling::all_settled);
    reveal(ticks_fine);
    reveal(tick_fine);
}

/// Every clock read up to view `k`.
#[verifier::spinoff_prover]
proof fn lemma_ticks_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        ticks_fine(h, cfg, ms[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(ran_so);
        reveal(run_told);
    }
    let w2 = led_of(run, units, k).0;
    let g = whole_of(run, units, k)[j];
    if led(w2, j) && run[k].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        lemma_stayed_there(h, cfg, run, units, ls, ms, k, j, x);
        lemma_home_settled(h, cfg, ms, run, units, k, leader(w2, j), x);
        lemma_settled_ticks(h, cfg, ms[j], g);
    } else {
        if j < led_of(run, units, k - 1).0.ls.len() {
            lemma_ticks_upto(h, cfg, run, units, ls, ms, k - 1, j, x);
        }
        lemma_ticks_next(h, cfg, run, units, ls, ms, k - 1, j, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_next_put(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !ends_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let w2 = led_of(run, units, i + 1).0;
            !(led(w2, j) && run[i + 1].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            whole_of(run, units, i + 1)[j] == put_all(
                if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() },
                w2.ls[j].acts.skip(if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }),
            )
        }),
{
    hide(put_all);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_put_shape(run[i], units[i], run[i + 1], w, w2, whole_of(run, units, i), j);
}

/// Recovery's acts read no clock.
proof fn lemma_ticks_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        ticks_fine(h, cfg, l, b),
        tickless(xs),
        0 <= o <= r.steps.len(),
    ensures
        ticks_fine(h, cfg, l, woven(r, addrs, true, o, b, xs)),
{
    let q = |y: Act| !(y is Tick);
    assert(steps_all(r, addrs, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(is_rec(ys[i]));
        }
    }
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        reveal(tickless);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(!(xs[i] is Tick));
        }
    }
    lemma_on_woven(r, addrs, true, o, b, xs, q);
    let g = woven(r, addrs, true, o, b, xs);
    assert(b.is_prefix_of(g) && forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Tick)) by {
        reveal(goes_on);
        assert forall|i: int| b.len() <= i < g.len() implies !((#[trigger] g[i]) is Tick) by {
            assert(q(g[i]));
        }
    }
    lemma_fine_take(h, cfg, l, b, g);
}

/// One unit, the connection not open after it.
#[verifier::spinoff_prover]
proof fn lemma_ticks_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        ({
            let w2 = led_of(run, units, i + 1).0;
            !(led(w2, j) && run[i + 1].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)
        }),
        j < led_of(run, units, i).0.ls.len() ==> ticks_fine(h, cfg, ms[j], whole_of(run, units, i)[j]),
    ensures
        ticks_fine(h, cfg, ms[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(ran_so);
        reveal(run_told);
    }
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let g = whole_of(run, units, i + 1)[j];
    let b = if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
    let xs = w2.ls[j].acts.skip(if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 });
    if j >= w.ls.len() {
        lemma_fine_none(h, cfg, ms[j]);
    }
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    if ends_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_ends_shape(h, old, u, new, w, w2, whole_of(run, units, i), j);
        let y = lemma_unit_ticks(h, cfg, run, units, i, j);
        assert(tickless(xs)) by {
            if y {
                crate::home_end::lemma_transmit_acts(h, cfg, run, units, i, j);
                crate::judged_run::lemma_unit_grew(h, old, u, new, w, w2, j);
                let m = w.ls[j].acts.len() as int;
                assert(xs =~= seq![Act::Tick { at: old.hist.len() as int }]);
                assert(xs.len() == 1);
                assert(w2.ls[j].acts.len() == m + 1);
                assert(w2.ls[j].acts[m] is Sent);
                assert(xs[0] == w2.ls[j].acts[m]);
            }
        }
        let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
        lemma_ticks_woven(h, cfg, ms[j], end_ld(old, u->Transmit_now, new, c), new.slots[c].addrs, o, b, xs);
        return ;
    }
    lemma_next_put(h, cfg, run, units, i, j);
    let y = lemma_unit_ticks(h, cfg, run, units, i, j);
    if y {
        lemma_ticks_tick(h, cfg, run, units, ls, ms, i, j, x);
        lemma_put_one(b, xs[0]);
        assert(xs =~= seq![xs[0]]);
    } else {
        lemma_ticks_none(h, cfg, ms[j], b, xs);
    }
}

proof fn lemma_ticks_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        ticks_fine(h, cfg, l, b),
        tickless(xs),
    ensures
        ticks_fine(h, cfg, l, put_all(b, xs)),
{
    reveal(tickless);
    lemma_put_ticks(b, xs);
    lemma_fine_take(h, cfg, l, b, put_all(b, xs));
}

proof fn lemma_put_one(b: Seq<Act>, x: Act)
    requires
        x is Tick,
    ensures
        put_all(b, seq![x]) == b.push(x),
{
    reveal_with_fuel(put_all, 2);
    assert(seq![x].drop_last() =~= Seq::<Act>::empty());
}

/// The clock read of unit `i`.
#[verifier::spinoff_prover]
proof fn lemma_ticks_tick(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, x: Addr)
    requires
        ran_so(h, cfg, run, units, ls, ms, j, x),
        0 <= i < units.len(),
        led(led_of(run, units, i).0, j),
        ticks_fine(h, cfg, ms[j], whole_of(run, units, i)[j]),
    ensures
        ticks_fine(h, cfg, ms[j], whole_of(run, units, i)[j].push(Act::Tick { at: run[i].hist.len() as int })),
{
    hide(whole_of);
    let w = led_of(run, units, i).0;
    let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
    lemma_view_fine(h, cfg, run, units, ls, ms, i, c, j, x);
    let at = run[i].hist.len() as int;
    lemma_fine_push(h, cfg, ms[j], whole_of(run, units, i)[j], Act::Tick { at }, at);
}

proof fn lemma_fine_none(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        ticks_fine(h, cfg, l, Seq::empty()),
{
    reveal(ticks_fine);
}

proof fn lemma_fine_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, at: int)
    requires
        ticks_fine(h, cfg, l, a),
        y == (Act::Tick { at }),
        tick_fine(h, cfg, l, a, at),
    ensures
        ticks_fine(h, cfg, l, a.push(y)),
{
    reveal(ticks_fine);
    let b = a.push(y);
    assert forall|n: int| 0 <= n < b.len() implies ((#[trigger] b[n]) matches Act::Tick { at } ==> tick_fine(h, cfg, l, b.take(n), at)) by {
        assert(b.take(n) =~= a.take(n));
        assert(a.take(a.len() as int) =~= a);
        if n < a.len() {
            assert(b[n] == a[n]);
        }
    }
}

/// Of the whole lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_ticks_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        ticks_shut(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls) && lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    reveal(ticks_shut);
    assert forall|x: Addr| #[trigger] one_address(h, ms[j], x) implies ticks_fine(h, cfg, ms[j], ms[j].acts) by {
        crate::home_end::lemma_stayed_end(h, cfg, run, units, ls, j, x);
        assert(ran_so(h, cfg, run, units, ls, ms, j, x)) by {
            reveal(ran_so);
        }
        lemma_ticks_upto(h, cfg, run, units, ls, ms, n, j, x);
    }
}

} // verus!
