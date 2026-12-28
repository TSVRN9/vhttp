//! A datagram dropped for want of fresh connection IDs (`Unit::Dropped`) came in a turn whose draw was unlucky by the master's own measure
//! (`master::unlucky`): what the route table held of the pool's candidates was drawn in an earlier turn, or for the same turn's timer, or
//! is a client's first choice.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::answers::{lemma_draw_place, lemma_slot_alive};
#[cfg(verus_keep_ghost)]
use crate::challenged::rank_of;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::id_table::*;
#[cfg(verus_keep_ghost)]
use crate::io::{first_of, second_of, RAND_POOL};
use crate::issued::*;
use crate::lives::*;
#[cfg(verus_keep_ghost)]
use crate::master_proof::lemma_tick_prefix;
use crate::master::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::route::find_key;
#[cfg(verus_keep_ghost)]
use quictls::drawn::draws_of;

verus! {

/// The last clock read is the same until the next.
pub proof fn lemma_tick_run(h: Seq<Ev>, r: int, i: int)
    requires
        0 <= r <= i,
        forall|x: int| r < x <= i ==> !(#[trigger] h[x] is Clock),
    ensures
        tick_of(h, i) == tick_of(h, r),
    decreases i,
{
    if r < i {
        lemma_tick_run(h, r, i - 1);
    }
}

/// An ID made in `s` before rank `(r, 1)` was drawn before the turn of the draw `h[r]`, or is a candidate of its first pool.
proof fn lemma_made_early(s: Seq<Ev>, h: Seq<Ev>, r: int, x: Seq<u8>, y: (int, int))
    requires
        s.is_prefix_of(h),
        turn_draw(s, r),
        id_made_at(s, x, y),
        rank_of(y) < rank((r, 1)),
    ensures
        was_drawn(h, r - 1, Use::Id, x) || exists|c: int| 0 <= c < n_cands() && #[trigger] cand(first_of(s[r]->Rand_bytes), c) == x,
{
    let o = choose|o: int| #[trigger] drawn_at(s, s.len() as int, Use::Id, x, y.0, o) && (o == y.1 || spare_for(y.1, o));
    assert(quic::conn::RAND_LEN == 129 && RAND_POOL == 579 && DRAW_K == 12 && N_RANGES == 12);
    assert(s[y.0] is Rand);
    if y.0 < r {
        assert(y.0 != r - 1);
        lemma_tick_prefix(s, h, y.0);
        assert(h[y.0] == s[y.0]);
        assert(drawn_at(h, r - 1, Use::Id, x, y.0, o));
    } else {
        assert(y.0 == r);
        assert(y.1 < quic::conn::RAND_LEN);
        assert(o < RAND_POOL);
        let c = choose|c: int| 0 <= c < n_cands() && #[trigger] cand_off(c) == o;
        let b = s[r]->Rand_bytes;
        assert(cand(first_of(b), c) =~= b.subrange(o, o + 8));
        assert(cand(first_of(b), c) == x);
    }
}

/// An id the server drew for a connection that lives was drawn before the turn began, or in this very draw.
#[verifier::spinoff_prover]
proof fn lemma_held_drawn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, r: int, x: Seq<u8>, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        half_at(run[k].hist, r, false, units[k]->Dropped_pool),
        drawn_to(run, units, k) <= rank((r, 1)),
        tick_of(h, r) == r - 1,
        run[k].slots.contains_key(c),
        draws_of(run[k].slots[c].q).contains(x),
    ensures
        id_known(h, ls, r, x) || (exists|b: int| 0 <= b < n_cands() && #[trigger] cand(first_of(h[r]->Rand_bytes), b) == x),
{
    hide(server_ok_run);
    let (s, w, tk) = (run[k], led_of(run, units, k).0, led_of(run, units, k).2);
    lemma_slot_alive(h, cfg, run, units, ls, k, c);
    let j = w.who[c];
    let g = draws_of(s.slots[c].q);
    assert(g.contains(x));
    let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(id_places_told(s, w, tk, drawn_to(run, units, k))) by {
        reveal(led_at);
    }
    assert(w.ls[j].ids == given_of(tk, j));
    lemma_draw_place(s.hist, tk, j, g, w.ls[j], i);
    let y = w.ls[j].ids[i as u64];
    assert(w.ls[j].ids.dom().contains(i as u64));
    assert(issued(tk, j, i));
    assert(rank_of(y) < rank((r, 1)));
    lemma_made_early(s.hist, h, r, x, y);
    if !was_drawn(h, r - 1, Use::Id, x) {
        let b = choose|b: int| 0 <= b < n_cands() && #[trigger] cand(first_of(s.hist[r]->Rand_bytes), b) == x;
        assert(h[r] == s.hist[r]);
        assert(cand(first_of(h[r]->Rand_bytes), b) == x);
    }
}

/// What the table holds when the datagram is dropped was known when the turn began, or the two pools clash.
#[verifier::spinoff_prover]
proof fn lemma_held_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, r: int, a: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        half_at(run[k].hist, r, false, units[k]->Dropped_pool),
        drawn_to(run, units, k) <= rank((r, 1)),
        tick_of(h, r) == r - 1,
        0 <= a < n_cands(),
        find_key(run[k].route.cids, cand(units[k]->Dropped_pool, a)) is Some,
    ensures
        id_known(h, ls, r, cand(units[k]->Dropped_pool, a)) || pools_clash(first_of(h[r]->Rand_bytes), units[k]->Dropped_pool),
{
    hide(server_ok_run);
    let (s, w, tk) = (run[k], led_of(run, units, k).0, led_of(run, units, k).2);
    let p = units[k]->Dropped_pool;
    let x = cand(p, a);
    let c = find_key(s.route.cids, x)->0;
    lemma_ids_tied(h, cfg, run, units, k);
    assert(s.slots.contains_key(c) && quictls::api::id_known(s.slots[c].q, od_of(w, c), x)) by {
        reveal(ids_tied);
        reveal(ids_led);
    }
    lemma_slot_alive(h, cfg, run, units, ls, k, c);
    let j = w.who[c];
    if x == od_of(w, c) {
        lemma_led_heard(h, cfg, run, units, k);
        lemma_born_heard(s, w, c);
        lemma_there_at(h, s.hist, w.ls[j], ls[j], r);
        assert(ls[j].odcid == x);
    } else {
        lemma_held_drawn(h, cfg, run, units, ls, k, r, x, c);
    }
}

/// A life that a slot leads began with a datagram.
proof fn lemma_born_heard(s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        w.who.contains_key(c),
    ensures
        0 <= born(w.ls[w.who[c]]) < s.hist.len() && s.hist[born(w.ls[w.who[c]])] is Recv,
{
    let l = w.ls[w.who[c]];
    assert(told_by(s.hist, s.cfg.chains, l, s.slots[c].q.log)) by {
        reveal(heard_ok);
    }
    reveal(told_by);
    reveal(acts_in);
    assert(ticks_ok(s.hist, l));
    assert(l.acts[0] is Opened || l.acts[0] is Refused);
}

/// One there now was there when the turn began.
proof fn lemma_there_at(h: Seq<Ev>, s: Seq<Ev>, l: Life, m: Life, r: int)
    requires
        s.is_prefix_of(h),
        life_grows(l, m),
        ticks_ok(s, l),
        ticks_ok(h, m),
        turn_draw(s, r),
        work_free(s, r),
        s[born(l)] is Recv,
        !gone_by(m, s.len() as int),
    ensures
        until_tick(m, r - 1) is Some,
{
    assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
    let b = born(l);
    assert(b == born(m));
    assert(b < r - 1) by {
        assert(s[r - 1] is Clock && s[r] is Rand);
    }
    assert(h[r - 1] == s[r - 1]);
    if !ticked(m, r - 1) {
        assert(m.acts.last() is Gone);
        let g = m.acts.last()->Gone_at;
        assert(m.acts.last() == (Act::Gone { at: g }));
        lemma_gone_ticked(h, m, s.len() as int, r - 1);
    }
}

/// One that went at `n` or later saw the clock reads before.
proof fn lemma_gone_ticked(h: Seq<Ev>, m: Life, n: int, t: int)
    requires
        ticks_ok(h, m),
        m.acts.last() is Gone,
        n < m.acts.last()->Gone_at,
        born(m) < t < n,
        t < h.len() && h[t] is Clock,
    ensures
        ticked(m, t),
{
}

/// So the draw of the turn was unlucky.
#[verifier::spinoff_prover]
pub proof fn lemma_dropped_unlucky(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int) -> (r: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        ev_data(h[at]) == units[k]->Dropped_d,
        starved(units[k]->Dropped_pool, run[k].route, draw_od(run[k].route, units[k]->Dropped_d)),
    ensures
        tick_of(h, at) < r < at,
        unlucky(h, ls, r),
{
    hide(server_ok_run);
    hide(run_ok);
    let s = run[k];
    let p = units[k]->Dropped_pool;
    assert(crate::draws::draws_once(run, units)) by {
        reveal(run_ok);
    }
    lemma_place_of(run, units, k);
    let r = place_of(run, units, k).0;
    assert(half_at(s.hist, r, false, p));
    assert(h[r] == s.hist[r] && h[r - 1] == s.hist[r - 1]);
    assert(tick_of(h, r) == r - 1) by {
        reveal_with_fuel(tick_of, 3);
    }
    assert forall|x: int| r < x <= at implies !(#[trigger] h[x] is Clock) by {
        if x < at {
            assert(h[x] == s.hist[x]);
        }
    }
    lemma_tick_run(h, r, at);
    if !pools_clash(first_of(h[r]->Rand_bytes), p) {
        lemma_few_known(h, cfg, run, units, ls, k, at, r);
    }
    r
}

/// Too few candidates were fresh when the turn began, if the two pools do not clash (`lemma_dropped_unlucky`, apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_few_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int, r: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        half_at(run[k].hist, r, false, units[k]->Dropped_pool),
        drawn_to(run, units, k) <= rank((r, 1)),
        tick_of(h, r) == r - 1,
        !pools_clash(first_of(h[r]->Rand_bytes), units[k]->Dropped_pool),
        0 <= at < h.len() && h[at] is Recv,
        tick_of(h, at) == tick_of(h, r),
        starved(units[k]->Dropped_pool, run[k].route, draw_od(run[k].route, ev_data(h[at]))),
    ensures
        few_fresh(h, ls, r, units[k]->Dropped_pool),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(ticks_ok);
    let (s, p) = (run[k], units[k]->Dropped_pool);
    assert forall|a: int| 0 <= a < n_cands() && find_key(s.route.cids, cand(p, a)) is Some implies id_known(h, ls, r, #[trigger] cand(p, a)) by {
        lemma_held_known(h, cfg, run, units, ls, k, r, a);
    }
    lemma_few(h, ls, r, at, p, s.route);
}

/// Too few candidates fresh to the table are too few fresh to the history.
proof fn lemma_few(h: Seq<Ev>, ls: Seq<Life>, r: int, at: int, p: Seq<u8>, t: quic::route::SpecTable)
    requires
        forall|a: int| 0 <= a < n_cands() && find_key(t.cids, cand(p, a)) is Some ==> id_known(h, ls, r, #[trigger] cand(p, a)),
        0 <= at < h.len() && h[at] is Recv,
        tick_of(h, at) == tick_of(h, r),
        starved(p, t, draw_od(t, ev_data(h[at]))),
    ensures
        few_fresh(h, ls, r, p),
{
    reveal(few_fresh);
    let od = draw_od(t, ev_data(h[at]));
    let f = |c: int| bad_cand(p, t, od, c);
    let g = |c: int| id_known(h, ls, r, cand(p, c)) || exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c);
    let all = vstd::set_lib::set_int_range(0, n_cands());
    assert forall|c: int| all.filter(f).contains(c) implies all.filter(g).contains(c) by {
        if od == Some(cand(p, c)) {
            assert(brings(h, at, cand(p, c)));
        }
    }
    vstd::set_lib::lemma_len_subset(all.filter(f), all.filter(g));
}

} // verus!
