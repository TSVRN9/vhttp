//! A turn against the lives (for clause E6, `crate::moves`): which slot leads a life that the master finds there at a clock read, that it
//! is the same slot at every later one, and that a turn whose draw cost it its timer's or its work's unit (`waits::bad_draw`) is one the
//! master leaves out, too (`master::unlucky`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::answers::{gone_later, lemma_draw_place, lemma_gone_later};
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::fair::{cids_after, work_starved};
use crate::heard::*;
use crate::id_table::*;
#[cfg(verus_keep_ghost)]
use crate::io::{first_of, second_of};
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master_proof::lemma_tick_prefix;
#[cfg(verus_keep_ghost)]
use crate::named::{later, lemma_later};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::units::timer_due;
#[cfg(verus_keep_ghost)]
use crate::waits::bad_draw;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::route::find_key;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::drawn::draws_of;

verus! {

/// Slot `c` leads life `j` at view `k` of the run.
pub open spec fn leads(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int) -> bool {
    let w = led_of(run, units, k).0;
    run[k].slots.contains_key(c) && w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len()
}

/// The clock is read first in the turn that begins at view `k`.
pub open spec fn clock_next(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    0 <= k < units.len() && (units[k] matches Unit::Observe { e } && e is Clock)
}

/// The life of a slot at view `k` reads the clock with the next turn.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_ticks(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        clock_next(run, units, k),
        run[k].slots.contains_key(c),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
    ensures
        ({
            let (w, n) = (led_of(run, units, k).0, run[k].hist.len() as int);
            let j = w.who[c];
            &&& leads(run, units, k, c, j)
            &&& 0 <= j < ls.len()
            &&& until_tick(ls[j], n) == Some(w.ls[j].acts)
            &&& life_grows(w.ls[j], ls[j])
            &&& led_of(run, units, k + 1).0.who == w.who
            &&& led_of(run, units, k + 1).0.ls[j].acts == w.ls[j].acts.push(Act::Tick { at: n })
        }),
{
    hide(server_ok_run);
    let (w, n) = (led_of(run, units, k).0, run[k].hist.len() as int);
    lemma_led_step(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    lemma_gone_later(h, cfg, run, units, k + 1, units.len() as int);
    reveal(lives_are);
    reveal(later);
    assert(run[k].slots.dom().contains(c));
    assert(w.who.dom().contains(c));
    let j = w.who[c];
    let w2 = led_of(run, units, k + 1).0;
    lemma_tick_on(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), j);
    let m = ls[j];
    assert(life_grows(w.ls[j], m) && life_grows(w2.ls[j], m));
    let l = w2.ls[j];
    let z = l.acts.len() - 1;
    assert(m.acts.take(l.acts.len() as int)[z] == l.acts[z]);
    assert(m.acts[z] == (Act::Tick { at: n }));
    assert(m.acts.take(z) =~= w.ls[j].acts) by {
        assert forall|i: int| 0 <= i < z implies m.acts[i] == w.ls[j].acts[i] by {
            assert(m.acts.take(z)[i] == m.acts[i]);
        }
    }
    reveal(ticks_all);
    lemma_one_tick(h, m, n, z);
}

/// The acts before the only tick of `at` are those before act `i`.
proof fn lemma_one_tick(h: Seq<Ev>, l: Life, at: int, i: int)
    requires
        ticks_ok(h, l),
        0 <= i < l.acts.len(),
        l.acts[i] == (Act::Tick { at }),
    ensures
        until_tick(l, at) == Some(l.acts.take(i)),
{
    let e = choose|e: int| 0 <= e < l.acts.len() && l.acts[e] == (Act::Tick { at });
    assert(l.acts[e] == (Act::Tick { at }));
    assert(e == i);
}

/// The clock read is an act of each life that a slot leads.
proof fn lemma_tick_on(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int)
    requires
        u matches Unit::Observe { e } && e is Clock,
        0 <= j < r.0.ls.len(),
        !over(r.0.ls[j]),
    ensures
        ({
            let l = led_next(old, u, new, p, r).0.ls[j];
            l.acts == r.0.ls[j].acts.push(Act::Tick { at: old.hist.len() as int }) && j < led_next(old, u, new, p, r).0.ls.len()
                && led_next(old, u, new, p, r).0.who == r.0.who
        }),
{
    reveal(led_next);
    reveal(acts_next);
    reveal(moved_next);
}

/// Each life's clock reads are in order (`ticks_ok`).
#[verifier::opaque]
pub open spec fn ticks_all(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j])
}

/// A life with acts before the clock read right after view `k` is one that a slot leads there.
#[verifier::spinoff_prover]
pub proof fn lemma_tick_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        until_tick(ls[j], run[k].hist.len() as int) is Some,
    ensures
        leads(run, units, k, c, j),
{
    hide(server_ok_run);
    let (w, n) = (led_of(run, units, k).0, run[k].hist.len() as int);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    reveal(later);
    reveal(ticks_all);
    let m = ls[j];
    let i = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: n });
    assert(ticks_ok(h, m));
    assert(m.acts[i] is Tick);
    assert(born(m) < n);
    assert(j < w.ls.len());
    let l = w.ls[j];
    assert(life_grows(l, m) && ticks_ok(run[k].hist, l));
    if over(l) {
        let z = l.acts.len() - 1;
        assert(m.acts.take(l.acts.len() as int)[z] == l.acts[z]);
        assert(m.acts[z] is Gone);
        assert(m.acts.len() == l.acts.len());
        assert(m.acts.take(l.acts.len() as int)[i] == l.acts[i]);
        assert(l.acts[i] is Tick);
        assert(false);
    }
    assert(led(w, j));
    let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
    assert(w.who.dom().contains(c));
    c
}

/// A unit gives no slot a life that there was: a slot that leads one led it before.
#[verifier::spinoff_prover]
proof fn lemma_who_unit(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId)
    requires
        led_next(old, u, new, p, r).0.who.contains_key(c),
        led_next(old, u, new, p, r).0.who[c] < r.0.ls.len(),
    ensures
        r.0.who.contains_key(c),
        r.0.who[c] == led_next(old, u, new, p, r).0.who[c],
{
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(led_next);
    reveal(moved_next);
}

/// The slot that leads a life at two views leads it at every view between them.
#[verifier::spinoff_prover]
pub proof fn lemma_leads_between(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, i: int, b: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= a <= i <= b <= units.len(),
        leads(run, units, a, c, j),
        leads(run, units, b, c, j),
    ensures
        leads(run, units, i, c, j),
    decreases b - i,
{
    hide(server_ok_run);
    if i < b {
        let r = led_of(run, units, b - 1);
        lemma_led_step(h, cfg, run, units, b - 1);
        lemma_later(h, cfg, run, units, a, b - 1);
        reveal(later);
        assert(j < r.0.ls.len());
        lemma_who_unit(run[b - 1], units[b - 1], run[b], place_of(run, units, b - 1), r, c);
        assert(r.0.who.dom().contains(c));
        assert(run[b - 1].slots.dom().contains(c));
        lemma_leads_between(h, cfg, run, units, a, i, b - 1, c, j);
    }
}

/// The slot that leads a life at a view led it at every view since the life was there.
#[verifier::spinoff_prover]
pub proof fn lemma_same_slot(
    h: Seq<Ev>,
    cfg: SpecConfig,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    a: int,
    b: int,
    c: ConnId,
    d: ConnId,
    j: int,
)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= a <= b <= units.len(),
        leads(run, units, a, c, j),
        leads(run, units, b, d, j),
    ensures
        c == d,
    decreases b - a,
{
    hide(server_ok_run);
    if a == b {
        lemma_led_heard(h, cfg, run, units, a);
    } else {
        let r = led_of(run, units, b - 1);
        lemma_led_step(h, cfg, run, units, b - 1);
        lemma_later(h, cfg, run, units, a, b - 1);
        reveal(later);
        assert(j < r.0.ls.len());
        lemma_who_unit(run[b - 1], units[b - 1], run[b], place_of(run, units, b - 1), r, d);
        assert(r.0.who.dom().contains(d));
        assert(run[b - 1].slots.dom().contains(d));
        lemma_same_slot(h, cfg, run, units, a, b - 1, c, d, j);
    }
}

// =====================================================================================================================
// A bad draw is an unlucky one
// =====================================================================================================================

/// What the table holds at view `k` was known when the turn that begins there drew.
#[verifier::spinoff_prover]
proof fn lemma_table_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        clock_next(run, units, k),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() + 1 < h.len(),
        h[run[k].hist.len() as int] is Clock,
        !(h[run[k].hist.len() as int + 1] is Clock),
        find_key(run[k].route.cids, x) is Some,
    ensures
        id_known(h, ls, run[k].hist.len() as int + 1, x),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let n = s.hist.len() as int;
    assert(tick_of(h, n + 1) == n) by {
        reveal_with_fuel(tick_of, 3);
    }
    let c = find_key(s.route.cids, x)->0;
    lemma_ids_tied(h, cfg, run, units, k);
    assert(s.slots.contains_key(c) && quictls::api::id_known(s.slots[c].q, od_of(w, c), x)) by {
        reveal(ids_tied);
        reveal(ids_led);
    }
    lemma_slot_ticks(h, cfg, run, units, ls, k, c);
    let j = w.who[c];
    if x == od_of(w, c) {
        assert(until_tick(ls[j], tick_of(h, n + 1)) is Some && ls[j].odcid == x);
    } else {
        lemma_drawn_known(h, cfg, run, units, k, c, x);
    }
}

/// A connection ID that a connection drew by view `k` was drawn before the event after it.
pub(crate) proof fn lemma_drawn_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist.is_prefix_of(h),
        leads(run, units, k, c, led_of(run, units, k).0.who[c]),
        draws_of(run[k].slots[c].q).contains(x),
    ensures
        was_drawn(h, run[k].hist.len() as int, Use::Id, x),
{
    hide(server_ok_run);
    let (s, w, tk) = (run[k], led_of(run, units, k).0, led_of(run, units, k).2);
    let j = w.who[c];
    let g = draws_of(s.slots[c].q);
    let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(id_places_told(s, w, tk, drawn_to(run, units, k))) by {
        reveal(led_at);
    }
    assert(w.ls[j].ids == given_of(tk, j));
    lemma_draw_place(s.hist, tk, j, g, w.ls[j], i);
    lemma_made_before(s.hist, h, x, w.ls[j].ids[i as u64]);
}

/// An ID made in `s` was drawn before the event after it.
proof fn lemma_made_before(s: Seq<Ev>, h: Seq<Ev>, x: Seq<u8>, y: (int, int))
    requires
        s.is_prefix_of(h),
        id_made_at(s, x, y),
    ensures
        was_drawn(h, s.len() as int, Use::Id, x),
{
    let o = choose|o: int| #[trigger] drawn_at(s, s.len() as int, Use::Id, x, y.0, o) && (o == y.1 || spare_for(y.1, o));
    lemma_tick_prefix(s, h, y.0);
    assert(h[y.0] == s[y.0]);
    assert(drawn_at(h, s.len() as int, Use::Id, x, y.0, o));
}

/// Too few candidates fresh to a table whose IDs were known when the turn drew are too few fresh to the history.
proof fn lemma_few_known(h: Seq<Ev>, ls: Seq<Life>, at: int, p: Seq<u8>, t: quic::route::SpecTable)
    requires
        forall|a: int| 0 <= a < n_cands() && find_key(t.cids, cand(p, a)) is Some ==> id_known(h, ls, at, #[trigger] cand(p, a)),
        starved(p, t, None),
    ensures
        few_fresh(h, ls, at, p),
{
    reveal(few_fresh);
    let f = |c: int| bad_cand(p, t, None, c);
    let g = |c: int| id_known(h, ls, at, cand(p, c)) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c);
    let all = vstd::set_lib::set_int_range(0, n_cands());
    assert forall|c: int| all.filter(f).contains(c) implies all.filter(g).contains(c) by {}
    vstd::set_lib::lemma_len_subset(all.filter(f), all.filter(g));
}

/// A turn from view `k` whose draw cost it its timer's or its work's unit is one the master leaves out.
#[verifier::spinoff_prover]
pub proof fn lemma_bad_unlucky(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, v1: SpecServer)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        clock_next(run, units, k),
        run[k].hist.is_prefix_of(h),
        v1.hist.is_prefix_of(h),
        h[run[k].hist.len() as int] is Clock,
        bad_draw(run[k], v1),
    ensures
        unlucky(h, ls, run[k].hist.len() as int + 1),
{
    hide(server_ok_run);
    let (s, n) = (run[k], run[k].hist.len() as int);
    assert(h[n + 1] == v1.hist[n + 1]);
    let b = h[n + 1]->Rand_bytes;
    let (p, q) = (first_of(b), second_of(b));
    assert forall|x: Seq<u8>| #[trigger] find_key(s.route.cids, x) is Some implies id_known(h, ls, n + 1, x) by {
        lemma_table_known(h, cfg, run, units, ls, k, x);
    }
    if !pools_clash(p, q) {
        if starved(p, s.route, None) {
            lemma_few_known(h, ls, n + 1, p, s.route);
        } else {
            let t1 = choose|t1: quic::route::SpecTable| #[trigger] cids_after(s.route, t1, p) && starved(q, t1, None);
            assert forall|a: int| 0 <= a < n_cands() && find_key(t1.cids, cand(q, a)) is Some implies id_known(h, ls, n + 1, #[trigger] cand(q, a)) by {
                if find_key(s.route.cids, cand(q, a)) is None {
                    let e = choose|e: int| 0 <= e < n_cands() && #[trigger] cand(p, e) == cand(q, a);
                    assert(cand(p, e) == cand(q, a));
                }
            }
            lemma_few_known(h, ls, n + 1, q, t1);
        }
    }
}

} // verus!
