//! A connection that decided to close, held the CONNECTION_CLOSE back and at a later clock read has left Closing without it: if nothing of the
//! client's came since a packet of its life, it still has no room to answer, so it has `lapsed` (or its time ran out) and nothing but its close
//! and its wake is due of it (RFC 9000 §8.1, §10.2). If more came since, the limit may let a datagram go and this says nothing.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::gone_free::{lemma_nothing_since, reason_shut};
use crate::theorem::*;
use crate::turn_lives::{clock_next, leads};
use crate::uses_held::{lemma_bytes_then, lemma_held_run, lemma_held_view, lemma_to_then, lemma_view_short, lemma_view_within, lemma_at_home};
use crate::uses_rest::done_for;
use crate::wrote::*;
use crate::exact::led_of;
use crate::gone::*;
use crate::gone_told::*;
use crate::gone_held::{lemma_sent_blind};
use crate::strip::{strip, starts};
use crate::moves::*;
use crate::outs::lives_told;
use crate::slept::lemma_stayed_at;
use crate::woven::{lemma_wholes_upto, whole, whole_of, wholes};
use crate::exact::lives_are;
use crate::turn_lives::ticks_all;
use crate::home_rtt::stayed;
use crate::strip::same_lives;
use crate::still::{all_within, within};
use quic::amp::{lacks_room, recv_sum, sent_sum};
use quic::api_spec::path_heard::tr;
use quic::conn::CLOSE_DATAGRAM_MAX;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The client stayed at `x`, and as of the clock read `h[n]` nothing came from there since the datagram with the packet of act `s`: too little
/// to answer with, to an address it never proved.
pub open spec fn left_at(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr, s: int) -> bool {
    &&& stayed_till(h, l, a, n, x)
    &&& 0 <= s < a.len()
    &&& a[s] matches Act::Opened { at, .. } && bytes_from(g, cfg, l, n as nat, x) <= bytes_from(g, cfg, l, (at + 1) as nat, x)
        && bytes_from(g, cfg, l, (at + 1) as nat, x) <= u64::MAX / 4
    &&& !validated(g, a, x)
}

/// The slot of `q` left Closing before the clock read `h[n]`, its connection with a reason to close and nothing that told of an end.
pub open spec fn left_held(q: SpecQuicServer, h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    &&& q.h3s.conn.v_phase_spec() is Closed
    &&& until_tick(l, n) matches Some(a) && reason_shut(h.take(n), cfg, l, a) && !end_told(h, a, n) && !asked_ever(h, a) && time_of(h, a) < u64::MAX
        && exists|x: Addr, s: int| #[trigger] left_at(h, h.take(n), cfg, l, a, n, x, s)
}

/// Its life has to end, or has lapsed.
#[verifier::spinoff_prover]
pub proof fn lemma_left_done(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        left_held(t.r.views[k].slots[c].q, h, cfg, ms[j], pos(t.r, k)),
    ensures
        done_for(h, cfg, ms[j], pos(t.r, k)),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let z = ms[j];
    let a = until_tick(z, n)->0;
    let g = h.take(n);
    if !must_close(g, cfg, z, a) {
        lemma_held_view(t, h, cfg, ls, ms, j, c, k);
        let (x, s) = choose|x: Addr, s: int| #[trigger] left_at(h, g, cfg, z, a, n, x, s);
        if lemma_left_why(t, h, cfg, ls, ms, j, c, k) {
            lemma_left_unanswered(t, h, cfg, ls, ms, j, c, k, x, s);
            lemma_nothing_since(t, h, cfg, ls, ms, j, c, k);
            reveal(lapsed);
        } else {
            lemma_left_timed(t, h, cfg, ls, ms, j, c, k, x);
        }
        assert(lapsed(g, cfg, z, a));
    }
}

/// The close was found held back, or a timer ran out by itself.
#[verifier::spinoff_prover]
proof fn lemma_left_why(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int) -> (held: bool)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        until_tick(ms[j], pos(t.r, k)) matches Some(a) && !end_told(h, a, pos(t.r, k)) && !asked_ever(h, a) && time_of(h, a) < u64::MAX,
    ensures
        held ==> held_since(t.run, t.units, t.at[k], c),
        !held ==> exists|m: int| #[trigger] timed_slot(t.run, t.units, m, t.at[k], c),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    let a = until_tick(ms[j], n)->0;
    crate::gone_held::lemma_why_closed(h, cfg, run, units, ls, i, c, j, a);
    held_since(run, units, i, c)
}

/// A timer that ran out had waited in full.
#[verifier::spinoff_prover]
proof fn lemma_left_timed(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, x: Addr)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        exists|m: int| #[trigger] timed_slot(t.run, t.units, m, t.at[k], c),
        stayed_till(h, ms[j], until_tick(ms[j], pos(t.r, k))->0, pos(t.r, k), x),
    ensures
        lapsed(h.take(pos(t.r, k)), cfg, ms[j], until_tick(ms[j], pos(t.r, k))->0),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    lemma_held_run(t, h, cfg, ls, ms, j, k);
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
    crate::gone_waited::lemma_timer_read(h, cfg, run, units, ls, ms, m, i, c, j, x, until_tick(ms[j], n)->0);
}

/// At a clock read after the slot that held the close back left Closing, no datagram of 1200 bytes may go to the client.
#[verifier::spinoff_prover]
proof fn lemma_left_unanswered(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, x: Addr, s: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        held_since(t.run, t.units, t.at[k], c),
        left_at(h, h.take(pos(t.r, k)), cfg, ms[j], until_tick(ms[j], pos(t.r, k))->0, pos(t.r, k), x, s),
    ensures
        !may_answer(h.take(pos(t.r, k)), cfg, ms[j], until_tick(ms[j], pos(t.r, k))->0),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    lemma_held_view(t, h, cfg, ls, ms, j, c, k);
    let z = ms[j];
    let a = until_tick(z, n)->0;
    let g = h.take(n);
    let o = a[s]->Opened_at;
    assert(left_run(h, cfg, run, units, ls, ms, i, j, c)) by {
        reveal(left_run);
    }
    let t0 = lemma_left_path(h, cfg, run, units, ls, ms, i, j, c, x, s, a);
    lemma_left_end(h, cfg, run, units, ls, ms, i, j, c, x, s, a, t0);
}

/// What the path counted is too little by the history until the clock read.
#[verifier::spinoff_prover]
proof fn lemma_left_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId, x: Addr, s: int, a: Seq<Act>, t0: Seq<quic::amp::AmpEv>)
    requires
        left_run(h, cfg, run, units, ls, ms, i, j, c),
        0 <= run[i].hist.len() <= h.len(),
        until_tick(ms[j], run[i].hist.len() as int) == Some(a),
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        left_at(h, h.take(run[i].hist.len() as int), cfg, ms[j], a, run[i].hist.len() as int, x, s),
        lacks_room(t0, CLOSE_DATAGRAM_MAX as nat),
        sent_sum(t0) <= bytes_to(h, a, x),
        bytes_from(h, cfg, ms[j], (a[s]->Opened_at + 1) as nat, x) <= recv_sum(t0),
    ensures
        !may_answer(h.take(run[i].hist.len() as int), cfg, ms[j], a),
{
    hide(server_ok_run);
    reveal(left_run);
    let n = run[i].hist.len() as int;
    let z = ms[j];
    let g = h.take(n);
    let o = a[s]->Opened_at;
    lemma_view_within(h, cfg, run, units, ls, i, j, c, z, a);
    assert(within(a[s], n));
    lemma_bytes_then(h, cfg, z, n, o + 1, x);
    lemma_to_then(h, a, n, x);
    lemma_at_home(h, cfg, z, a, n, x);
    assert(g.len() == n);
    crate::gone_held::lemma_no_room(t0, bytes_to(g, a, x), bytes_from(g, cfg, z, n as nat, x));
}

#[verifier::opaque]
pub open spec fn left_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId) -> bool {
    &&& server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls) && ticks_all(h, ls)
    &&& same_lives(ls, ms) && ms == whole(run, units, ls)
    &&& life_timed(h, ms[j]) && life_timed(h, ls[j]) && crate::strip::same_life(ls[j], ms[j]) && 0 <= j < ls.len()
    &&& 0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
    &&& 0 <= j < led_of(run, units, i).0.ls.len()
}

/// What the path counted at the view that held the close back.
#[verifier::spinoff_prover]
proof fn lemma_left_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId, x: Addr, s: int, a: Seq<Act>) -> (t0: Seq<quic::amp::AmpEv>)
    requires
        left_run(h, cfg, run, units, ls, ms, i, j, c),
        held_since(run, units, i, c),
        a == whole_of(run, units, i)[j],
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        stayed_till(h, ms[j], a, run[i].hist.len() as int, x),
        0 <= s < a.len(),
        a[s] is Opened,
    ensures
        lacks_room(t0, CLOSE_DATAGRAM_MAX as nat),
        sent_sum(t0) <= bytes_to(h, a, x),
        bytes_from(h, cfg, ms[j], (a[s]->Opened_at + 1) as nat, x) <= recv_sum(t0),
{
    let p = lemma_left_held_at(h, cfg, run, units, ls, ms, i, j, c, x, a);
    lemma_left_count(h, cfg, run, units, ls, ms, i, j, c, p, x);
    let t0 = tr(run[p].slots[c].q.h3s.conn.paths.paths, 0);
    lemma_left_opened(h, cfg, run, units, ls, ms, i, j, c, p, a, s);
    lemma_left_recv(h, cfg, run, units, ls, ms, i, j, c, p, x, a[s]->Opened_at + 1);
    lemma_left_sent(h, cfg, run, units, ls, ms, i, j, c, p, a, x);
    t0
}

/// The view that held the close back, the life already where it stayed.
#[verifier::spinoff_prover]
proof fn lemma_left_held_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId, x: Addr, a: Seq<Act>) -> (p: int)
    requires
        left_run(h, cfg, run, units, ls, ms, i, j, c),
        held_since(run, units, i, c),
        a == whole_of(run, units, i)[j],
        stayed_till(h, ms[j], a, run[i].hist.len() as int, x),
    ensures
        0 <= p < i,
        holds_back(run[p], units[p], c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        stayed(h, led_of(run, units, p).0, j, x),
{
    hide(server_ok_run);
    reveal(left_run);
    let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
    assert(run[p].slots.contains_key(c) && led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j
        && j < led_of(run, units, p).0.ls.len()) by {
        lemma_who_back(h, cfg, run, units, p, i, c);
        lemma_led_heard(h, cfg, run, units, p);
        reveal(world_ok);
    }
    let li = led_of(run, units, i).0.ls;
    crate::uses_rest::lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    crate::slept::lemma_stayed_at(h, cfg, run, units, li, p, i, j, x);
    p
}

/// What its first path counted there.
#[verifier::spinoff_prover]
proof fn lemma_left_count(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId, p: int, x: Addr)
    requires
        left_run(h, cfg, run, units, ls, ms, i, j, c),
        0 <= p < i,
        holds_back(run[p], units[p], c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        stayed(h, led_of(run, units, p).0, j, x),
    ensures
        clock_next(run, units, p),
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == x,
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
        sent_sum(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0)) == bytes_to(h, led_of(run, units, p).0.ls[j].acts, x),
{
    hide(server_ok_run);
    reveal(left_run);
    assert(clock_next(run, units, p));
    lemma_view_short(h, cfg, run, units, ls, p, c, j, x);
}

/// The packet of act `s` was opened before the view.
#[verifier::spinoff_prover]
proof fn lemma_left_opened(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId, p: int, a: Seq<Act>, s: int)
    requires
        left_run(h, cfg, run, units, ls, ms, i, j, c),
        0 <= p < i,
        holds_back(run[p], units[p], c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        0 <= s < a.len(),
        a[s] is Opened,
    ensures
        0 <= a[s]->Opened_at < run[p].hist.len(),
{
    hide(server_ok_run);
    reveal(left_run);
    crate::gone_held::lemma_in_view(h, cfg, run, units, p, i, c, j, a, s);
}

/// What the path of the view that held it counted as received.
#[verifier::spinoff_prover]
proof fn lemma_left_recv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId, p: int, x: Addr, m: int)
    requires
        left_run(h, cfg, run, units, ls, ms, i, j, c),
        0 <= p < i,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        clock_next(run, units, p),
        holds_back(run[p], units[p], c),
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == x,
        0 <= m <= run[p].hist.len(),
    ensures
        bytes_from(h, cfg, ms[j], m as nat, x) <= recv_sum(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0)),
{
    reveal(left_run);
    assert(ticks_ok(h, ls[j])) by {
        reveal(ticks_all);
    }
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(crate::exact::lives_are);
    }
    crate::gone_held::lemma_apart(h, cfg, run, units, p, c);
    crate::gone_held::lemma_born_before(h, cfg, run, units, ls, p, p, c, j);
    crate::gone_held::lemma_view_recv(h, cfg, run, units, ls, p, c, j, x, m);
    crate::gone_held::lemma_same_born(ls[j], ms[j]);
    crate::gone_held::lemma_bytes_blind(h, cfg, ls[j], ms[j], m as nat, x);
}

/// What the acts of an earlier view sent there, those of a later one sent too.
#[verifier::spinoff_prover]
proof fn lemma_left_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, c: ConnId, p: int, a: Seq<Act>, x: Addr)
    requires
        left_run(h, cfg, run, units, ls, ms, i, j, c),
        0 <= p < i,
        0 <= j < led_of(run, units, p).0.ls.len(),
        a == whole_of(run, units, i)[j],
    ensures
        bytes_to(h, led_of(run, units, p).0.ls[j].acts, x) <= bytes_to(h, a, x),
{
    hide(server_ok_run);
    reveal(left_run);
    let fs = whole_of(run, units, p);
    lemma_wholes_upto(h, cfg, run, units, p, p);
    assert(0 <= j < fs.len() && strip(fs[j]) == strip(led_of(run, units, p).0.ls[j].acts)) by {
        reveal(wholes);
    }
    lemma_wholes_upto(h, cfg, run, units, p, i);
    assert(fs[j].is_prefix_of(a));
    lemma_sent_blind(h, fs[j], x);
    lemma_sent_blind(h, led_of(run, units, p).0.ls[j].acts, x);
    crate::gone_held::lemma_sent_mono(h, fs[j], a, x);
}

} // verus!
