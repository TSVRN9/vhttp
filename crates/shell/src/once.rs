//! What a Retry gives its client is given to no one else in its turn (`master::retry_once`): a turn takes one datagram, so the one the
//! Retry answers is the only one that another Retry could answer or a connection could begin with, and it began none.
//! docs/areas/cl-witness.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::named::*;
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
#[cfg(verus_keep_ghost)]
use crate::taken::lemma_added;
use crate::theorem::*;
use crate::wrote::*;

verus! {

/// No datagram came between a turn's draw and the one its work takes.
proof fn lemma_only_one(h: Seq<Ev>, q: int, x: int, y: int)
    requires
        1 <= x < y < h.len(),
        h[0] is Start,
        h[x] is Recv && h[y] is Recv,
        turn_draw(h.take(y), q),
        work_free(h.take(y), q),
    ensures
        tick_of(h, x) != tick_of(h, y),
{
    let g = h.take(y);
    assert(g[q - 1] == h[q - 1] && g[q] == h[q] && g[0] == h[0]);
    assert forall|i: int| q - 1 < i <= y implies !(#[trigger] h[i] is Clock) by {
        if i < y {
            assert(g[i] == h[i]);
        }
    }
    lemma_tick_at(h, q - 1, y);
    lemma_tick_before(h, x);
    assert(g[x] == h[x]);
}

/// Two datagrams received came in two turns.
#[verifier::spinoff_prover]
proof fn lemma_one_a_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, x: int, y: int)
    requires
        run_ok(h, cfg, run, units),
        1 <= x < y < h.len(),
        h[0] is Start,
        h[x] is Recv && h[y] is Recv,
    ensures
        tick_of(h, x) != tick_of(h, y),
{
    let k = lemma_added(h, cfg, run, units, y);
    let g = run[k].hist;
    assert(unit_turn(run[k], units[k]));
    assert(exists|q: int, p: Seq<u8>| #[trigger] half_at(g, q, false, p));
    let (q, p) = choose|q: int, p: Seq<u8>| #[trigger] half_at(g, q, false, p);
    lemma_only_one(h, q, x, y);
}

/// A life began with a datagram received.
pub proof fn lemma_born_of(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_told(h, cfg, l),
    ensures
        l.acts.len() > 0,
        0 <= born(l) < h.len() && h[born(l)] is Recv,
{
    reveal(all_came);
    assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
}

/// Unit `u` made no connection of a datagram.
pub open spec fn makes_none(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    !(u is Datagram) || !(crate::theorem::shell_route(old, u->Datagram_d, u->Datagram_from) is NewInitial) || new.slots == old.slots
}

/// Such a unit begins no life.
proof fn lemma_none_born(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        makes_none(old, u, new),
    ensures
        led_next(old, u, new, p, r).0.ls.len() == r.0.ls.len(),
{
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(moved_next);
}

/// Of a datagram.
proof fn lemma_begins_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k + 1].slots == run[k].slots,
        run[k].hist.len() < run[k + 1].hist.len(),
        0 <= j < ls.len(),
    ensures
        born(ls[j]) != run[k].hist.len(),
{
    hide(server_ok_run);
    lemma_none_begins(h, cfg, run, units, ls, k, j);
}

/// No life began with what such a unit added.
#[verifier::spinoff_prover]
pub proof fn lemma_none_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        makes_none(run[k], units[k], run[k + 1]),
        run[k].hist.len() < run[k + 1].hist.len(),
        0 <= j < ls.len(),
    ensures
        born(ls[j]) != run[k].hist.len(),
{
    hide(server_ok_run);
    let (a, b) = (led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls);
    lemma_none_born(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k));
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    reveal(later);
    reveal(lives_are);
    if j < a.len() {
        lemma_led_heard(h, cfg, run, units, k);
        reveal(heard_ok);
        lemma_born_of(run[k].hist, run[k].cfg, a[j]);
        assert(life_grows(a[j], ls[j]));
        assert(ls[j].acts.take(a[j].acts.len() as int)[0] == a[j].acts[0]);
    }
}

/// No connection was born in the turn of a datagram received after its first: a turn takes one (`master::born_turn_heard`).
#[verifier::spinoff_prover]
pub proof fn lemma_born_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        h.len() > 0 && h[0] is Start,
        0 <= at < h.len() && h[at] is Recv,
    ensures
        forall|j: int| 0 <= j < ls.len() ==> !born_with(h, #[trigger] ls[j], at),
{
    hide(server_ok_run);
    assert forall|j: int| 0 <= j < ls.len() implies !born_with(h, #[trigger] ls[j], at) by {
        let l = ls[j];
        if born_with(h, l, at) {
            assert(all_came(h, cfg, l));
            reveal(all_came);
            assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
            let x = born(l);
            assert(0 <= x < h.len() && h[x] is Recv);
            lemma_one_a_turn(h, cfg, run, units, x, at);
        }
    }
}

/// `retry_once`, of every datagram that is no connection's.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_once(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        1 <= at < h.len(),
        h[at] is Sent,
        !sent_by_life(ls, at),
    ensures
        retry_once(h, ls, at),
{
    hide(server_ok_run);
    reveal(retry_once);
    let n = units.len() as int;
    let k = crate::lifted::lemma_answerer(h, cfg, run, units, ls, at);
    lemma_led_heard(h, cfg, run, units, n);
    assert(run[n].hist == h);
    assert(tick_of(h, at) == tick_of(h, at - 1));
    assert forall|b: int| 0 < b < at && tick_of(h, b) == tick_of(h, at) && h[b] is Sent implies sent_by_life(ls, b) by {
        if !sent_by_life(ls, b) {
            let m = crate::lifted::lemma_answerer(h, cfg, run, units, ls, b);
            assert(tick_of(h, b) == tick_of(h, b - 1));
            lemma_one_a_turn(h, cfg, run, units, b - 1, at - 1);
        }
    }
    assert forall|j: int| 0 <= j < ls.len() implies tick_of(h, born(#[trigger] ls[j])) != tick_of(h, at) by {
        reveal(lives_are);
        reveal(heard_ok);
        lemma_born_of(h, run[n].cfg, ls[j]);
        lemma_begins_none(h, cfg, run, units, ls, k, j);
        let x = born(ls[j]);
        if x < at - 1 {
            lemma_one_a_turn(h, cfg, run, units, x, at - 1);
        } else {
            lemma_one_a_turn(h, cfg, run, units, at - 1, x);
        }
    }
}

} // verus!
