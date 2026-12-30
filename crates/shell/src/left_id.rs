//! RFC 9000 §5.1.1: a redraw that `server::serve_again` left due and recorded (`redue::left_by`) was refused a draw that repeats an
//! ID, or a token, or held the first ID of a connection alive at it (`lemma_left_excused`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
use crate::exact::led_of;
#[cfg(verus_keep_ghost)]
use crate::exact::lives_are;
use crate::lives::owns;
use crate::master::{born, gone_by, alive, client_id_drawn, id_draw_repeated, last_heard, packets_opened, takes, tick_of, was_drawn, Act, Life, Use};
use crate::new_ids::*;

use quic::route::{find_key, ConnId};
use quic::stateless::rfc_reset_token;
use quictls::drawn::draws_of;

verus! {

/// The view after the last unit from `j` below `k` that logged a packet of `c`'s, or after `j`: nothing was logged since.
proof fn lemma_last_heard_view(run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int, c: ConnId) -> (m: int)
    requires
        0 <= j < k < run.len(),
    ensures
        j < m <= k,
        m == j + 1 || crate::redue::heard(run[m - 1], run[m], c),
        forall|i: int| m <= i < k ==> !#[trigger] crate::redue::heard(run[i], run[i + 1], c),
    decreases k - j,
{
    if k == j + 1 {
        k
    } else if crate::redue::heard(run[k - 1], run[(k - 1) + 1], c) {
        k
    } else {
        let m = lemma_last_heard_view(run, units, j, k - 1, c);
        assert(!crate::redue::heard(run[k - 1], run[(k - 1) + 1], c));
        m
    }
}

/// From view `a` to view `b` with no ID issued and no slot opened, a slot there at `b` was there all along with the same IDs issued.
proof fn lemma_issued_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, d: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= a <= b <= units.len(),
        crate::redue::no_issue(run, units, a, b),
        run[b].slots.contains_key(d),
    ensures
        run[a].slots.contains_key(d),
        run[a].slots[d].q.h3s.conn.cids.issued_g == run[b].slots[d].q.h3s.conn.cids.issued_g,
    decreases b - a,
{
    if a < b {
        reveal(crate::redue::no_issue);
        let i = b - 1;
        assert(!(units[i] is Timer) && run[i].slots.contains_key(d));
        assert(unit_ok(run[i], units[i], run[i + 1])) by {
            reveal(server_ok_run);
        }
        crate::redue::lemma_unit_issued(run[i], units[i], run[i + 1], d);
        lemma_issued_kept(h, cfg, run, units, a, i, d);
    }
}

/// ... and was there at every view between.
proof fn lemma_slot_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, d: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= a <= b <= units.len(),
        crate::redue::no_issue(run, units, a, b),
        run[b].slots.contains_key(d),
    ensures
        forall|i: int| a <= i <= b ==> (#[trigger] run[i]).slots.contains_key(d),
    decreases b - a,
{
    hide(server_ok_run);
    lemma_issued_kept(h, cfg, run, units, a, b, d);
    if a < b {
        assert(crate::redue::no_issue(run, units, a + 1, b)) by {
            reveal(crate::redue::no_issue);
        }
        lemma_slot_there(h, cfg, run, units, a + 1, b, d);
    }
}


/// No packet of the connection's was logged from view `m` to view `k`.
proof fn lemma_quiet_log(run: Seq<SpecServer>, m: int, k: int, c: ConnId)
    requires
        0 <= m <= k < run.len(),
        forall|i: int| m <= i < k ==> !#[trigger] crate::redue::heard(run[i], run[i + 1], c),
    ensures
        run[k].slots[c].q.h3s.conn.rx_log.len() <= run[m].slots[c].q.h3s.conn.rx_log.len(),
    decreases k - m,
{
    if m < k {
        lemma_quiet_log(run, m, k - 1, c);
        assert(!crate::redue::heard(run[k - 1], run[(k - 1) + 1], c));
        reveal(crate::redue::heard);
    }
}

/// With no packet logged from view `m` to view `k`, the life has at `k` the last packet it had at `m`, and it had one.
#[verifier::spinoff_prover]
proof fn lemma_heard_same(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= k < units.len(),
        forall|i: int| m <= i <= k ==> (#[trigger] run[i]).slots.contains_key(c),
        forall|i: int| m <= i < k ==> !#[trigger] crate::redue::heard(run[i], run[i + 1], c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
    ensures
        ({
            let (a, b) = (led_of(run, units, m).0, led_of(run, units, k).0);
            &&& a.who.contains_key(c) && b.who.contains_key(c) && b.who[c] == a.who[c]
            &&& last_heard(b.ls[b.who[c]].acts) == last_heard(a.ls[a.who[c]].acts)
            &&& packets_opened(a.ls[a.who[c]].acts) > 0
        }),
{
    hide(server_ok_run);
    lemma_life_along(h, cfg, run, units, m, k, c);
    let (w1, w) = (led_of(run, units, m).0, led_of(run, units, k).0);
    let n = w1.who[c];
    let (a1, a) = (w1.ls[n].acts, w.ls[n].acts);
    lemma_opened_rx(h, cfg, run, units, m, c);
    lemma_opened_rx(h, cfg, run, units, k, c);
    lemma_quiet_log(run, m, k, c);
    lemma_same_heard(a1, a);
    lemma_past_opened(h, cfg, run, units, k, c);
}

/// With no packet logged from view `m` to view `k`, the last packet the life has taken at `k` is one of an event of view `m`.
#[verifier::spinoff_prover]
proof fn lemma_heard_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId) -> (at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= k < units.len(),
        forall|i: int| m <= i <= k ==> (#[trigger] run[i]).slots.contains_key(c),
        forall|i: int| m <= i < k ==> !#[trigger] crate::redue::heard(run[i], run[i + 1], c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
    ensures
        ({
            let w = led_of(run, units, k).0;
            &&& w.who.contains_key(c)
            &&& 0 <= at < run[m].hist.len()
            &&& last_heard(w.ls[w.who[c]].acts) == Some(at)
        }),
{
    hide(server_ok_run);
    lemma_heard_same(h, cfg, run, units, m, k, c);
    let w1 = led_of(run, units, m).0;
    let n = w1.who[c];
    let a1 = w1.ls[n].acts;
    let t = lemma_heard_act(a1);
    let at = a1[t]->Opened_at;
    crate::wrote::lemma_led_heard(h, cfg, run, units, m);
    assert(0 <= at < run[m].hist.len()) by {
        assert(w1.who.contains_key(c));
        assert(owns(run[m].hist, w1.owner, w1.ls[n], n));
        assert(takes(a1[t], at));
    }
    at
}

/// From view `m`, of the turn of unit `j`, with nothing logged since: what view `k` last heard is an event of `m`'s history, a part of
/// its own that holds the turn's draw.
#[verifier::spinoff_prover]
proof fn lemma_turn_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, m: int, k: int, c: ConnId, q: int) -> (at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        k < units.len(),
        quiet_from(run, j, m, k, c, q),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let (o, g) = (run[m].hist, run[k].hist);
            &&& w.who.contains_key(c)
            &&& part_of(o, g)
            &&& turn_draw(o, q)
            &&& o[q] == run[j].hist[q]
            &&& 0 <= at < o.len()
            &&& last_heard(w.ls[w.who[c]].acts) == Some(at)
        }),
{
    hide(server_ok_run);
    reveal(quiet_from);
    let (o, g) = (run[m].hist, run[k].hist);
    lemma_views_grow(h, cfg, run, units, j, m);
    lemma_views_grow(h, cfg, run, units, m, k);
    crate::taken::lemma_prefix(h, cfg, run, units, j);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    assert(o =~= g.take(o.len() as int));
    assert(run[j].hist =~= o.take(run[j].hist.len() as int));
    assert(run[j].hist[q] == o[q]);
    assert(part_of(o, g)) by {
        reveal(part_of);
    }
    lemma_heard_before(h, cfg, run, units, m, k, c)
}

/// `o` is the history `g` as it was.
#[verifier::opaque]
spec fn part_of(o: Seq<Ev>, g: Seq<Ev>) -> bool {
    o.len() <= g.len() && o == g.take(o.len() as int)
}

/// From view `m`, which holds the turn's draw `q` as view `j` does, to view `k` nothing was logged, and the slot was there.
#[verifier::opaque]
spec fn quiet_from(run: Seq<SpecServer>, j: int, m: int, k: int, c: ConnId, q: int) -> bool {
    &&& 0 <= j < m <= k
    &&& turn_draw(run[m].hist, q) && 0 <= q < run[j].hist.len()
    &&& forall|i: int| m <= i <= k ==> (#[trigger] run[i]).slots.contains_key(c)
    &&& forall|i: int| m <= i < k ==> !#[trigger] crate::redue::heard(run[i], run[i + 1], c)
}

/// The view `m` of a redraw left due from which nothing was logged since: it is still of that turn, whose draw its history holds.
#[verifier::spinoff_prover]
proof fn lemma_left_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int, c: ConnId) -> (m: int)
    requires
        run_ok(h, cfg, run, units),
        k < units.len(),
        crate::redue::left_by(run, units, k0, j, k, c),
    ensures
        quiet_from(run, j, m, k, c, run[k0].hist.len() + 1int),
{
    let q = run[k0].hist.len() + 1int;
    assert(0 <= k0 && k0 + 2 <= j < k && turn_draw(run[j].hist, q) && units[j] is Deferred && (forall|x: int| k0 <= x <= k ==> (#[trigger] run[x]).slots.contains_key(c))
        && (forall|i: int| j < i < k ==> #[trigger] crate::redue::heard(run[i], run[i + 1], c) ==> turn_draw(run[i + 1].hist, q))) by {
        reveal(crate::redue::left_by);
        reveal(crate::redue::noted);
        reveal(crate::redue::present);
    }
    assert(run.len() == units.len() + 1 && unit_ok(run[j], units[j], run[j + 1])) by {
        reveal(run_ok);
    }
    let m = lemma_last_heard_view(run, units, j, k, c);
    assert(run[j + 1].hist == run[j].hist);
    assert(turn_draw(run[m].hist, q)) by {
        if m > j + 1 {
            assert(crate::redue::heard(run[m - 1], run[(m - 1) + 1], c));
        }
    }
    assert(quiet_from(run, j, m, k, c, q)) by {
        reveal(quiet_from);
    }
    m
}

/// What a connection with a redraw left due (`redue::left_by`) last heard: an event of a view still in that turn or before.
#[verifier::spinoff_prover]
proof fn lemma_left_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int, c: ConnId) -> (z: (Seq<Ev>, int))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        k < units.len(),
        crate::redue::left_by(run, units, k0, j, k, c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
    ensures
        ({
            let (o, at) = z;
            let q = run[k0].hist.len() + 1int;
            let w = led_of(run, units, k).0;
            let a = w.ls[w.who[c]].acts;
            &&& w.who.contains_key(c)
            &&& part_of(o, run[k].hist)
            &&& turn_draw(o, q)
            &&& o[q] == run[j].hist[q]
            &&& 0 <= at < o.len()
            &&& last_heard(a) == Some(at)
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    let q = run[k0].hist.len() + 1int;
    let m = lemma_left_view(h, cfg, run, units, k0, j, k, c);
    let at = lemma_turn_heard(h, cfg, run, units, j, m, k, c, q);
    (run[m].hist, at)
}

/// An ID in the table when a redraw was left due was drawn before the turn, or is the first ID of a life alive at the turn's draw.
#[verifier::spinoff_prover]
proof fn lemma_left_owner(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k0: int, j: int,
    y: Seq<u8>) -> (n: Option<int>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        crate::redue::turn_from(run, units, k0, run[k0].hist.len() + 1int),
        k0 + 2 <= j < units.len(),
        crate::redue::no_issue(run, units, k0, j),
        find_key(run[j].route.cids, y) is Some,
    ensures
        ({
            let q = run[k0].hist.len() + 1int;
            match n {
                Some(n) => alive(h, ls, q).contains(n) && 0 <= n < ls.len() && ls[n].odcid == y,
                None => was_drawn(h, q - 1, Use::Id, y),
            }
        }),
{
    hide(server_ok_run);
    reveal(crate::redue::left_by);
    reveal(crate::redue::noted);
    reveal(crate::redue::present);
    let d = find_key(run[j].route.cids, y)->0;
    crate::id_table::lemma_ids_tied(h, cfg, run, units, j);
    let wj = led_of(run, units, j).0;
    assert(run[j].slots.contains_key(d) && quictls::api::id_known(run[j].slots[d].q, crate::id_table::od_of(wj, d), y)) by {
        reveal(crate::id_table::ids_tied);
        reveal(crate::id_table::ids_led);
    }
    lemma_issued_kept(h, cfg, run, units, k0, j, d);
    lemma_slot_there(h, cfg, run, units, k0, j, d);
    lemma_life_along(h, cfg, run, units, k0, j, d);
    let w0 = led_of(run, units, k0).0;
    let nd = w0.who[d];
    assert(run[k0 + 2].slots.contains_key(d));
    crate::answers::lemma_alive_at_draw(h, cfg, run, units, ls, k0, d);
    assert(wj.who[d] == nd && wj.ls[nd].odcid == w0.ls[nd].odcid);
    assert(ls[nd].odcid == w0.ls[nd].odcid);
    if y == w0.ls[nd].odcid {
        Some(nd)
    } else {
        assert(draws_of(run[k0].slots[d].q).contains(y));
        crate::wrote::lemma_led_heard(h, cfg, run, units, k0);
        crate::taken::lemma_prefix(h, cfg, run, units, k0);
        crate::turn_lives::lemma_drawn_known(h, cfg, run, units, k0, d, y);
        None
    }
}

/// The excuse where the bad candidate `x` of the turn's first pool is there twice.
proof fn lemma_twice(cfg: SpecConfig, ls: Seq<Life>, g: Seq<Ev>, o: Seq<Ev>, a: Seq<Act>, at: int, q: int, x: int, c2: int)
    requires
        o.len() <= g.len(),
        o == g.take(o.len() as int),
        turn_draw(o, q),
        0 <= at < o.len(),
        last_heard(a) == Some(at),
        0 <= x < n_cands() && 0 <= c2 < n_cands() && c2 != x,
        cand(crate::io::first_of(g[q]->Rand_bytes), c2) == cand(crate::io::first_of(g[q]->Rand_bytes), x),
    ensures
        id_draw_repeated(g, cfg, a),
{
    let y = cand(crate::io::first_of(g[q]->Rand_bytes), x);
    lemma_repeats(g, cfg, q, x, y);
    assert(g.take(g.len() as int) =~= g);
    lemma_draw_told(g, g, o, cfg, a, at, q, x);
}

/// The excuse where the bad candidate `x` of the turn's first pool was in the table (`lemma_left_owner`).
proof fn lemma_owned(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, g: Seq<Ev>, o: Seq<Ev>, a: Seq<Act>, at: int, q: int, x: int, owner: Option<int>)
    requires
        g.len() <= h.len(),
        g == h.take(g.len() as int),
        o.len() <= g.len(),
        o == g.take(o.len() as int),
        turn_draw(o, q),
        0 <= at < o.len(),
        last_heard(a) == Some(at),
        0 <= x < n_cands(),
        ({
            let y = cand(crate::io::first_of(g[q]->Rand_bytes), x);
            match owner {
                Some(n) => alive(h, ls, q).contains(n) && 0 <= n < ls.len() && ls[n].odcid == y,
                None => was_drawn(h, q - 1, Use::Id, y),
            }
        }),
    ensures
        id_draw_repeated(g, cfg, a) || client_id_drawn(g, ls, a),
{
    let y = cand(crate::io::first_of(g[q]->Rand_bytes), x);
    assert(g[q] == o[q]);
    match owner {
        Some(n) => {
            assert(alive(g, ls, q) =~= alive(h, ls, q));
            lemma_client_told(g, o, ls, a, at, q, x, n);
        },
        None => {
            assert(h[q] == g[q]);
            lemma_repeats(h, cfg, q, x, y);
            lemma_draw_told(h, g, o, cfg, a, at, q, x);
        },
    }
}

/// RFC 9000 §5.1.1: the excuses for a redraw left due and recorded (`redue::left_by`). Since the connection was last heard from, a
/// draw held the bytes of an ID drawn before or of another candidate, or the first ID of a connection alive at it.
#[verifier::spinoff_prover]
pub proof fn lemma_left_excused(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k0: int, j: int, k: int,
    c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        k < units.len(),
        crate::redue::left_by(run, units, k0, j, k, c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let a = w.ls[w.who[c]].acts;
            w.who.contains_key(c) && (id_draw_repeated(run[k].hist, cfg, a) || client_id_drawn(run[k].hist, ls, a))
        }),
{
    hide(server_ok_run);
    reveal(crate::redue::left_by);
    reveal(crate::redue::noted);
    reveal(crate::redue::present);
    let q = run[k0].hist.len() + 1int;
    let p = crate::io::first_of(run[j].hist[q]->Rand_bytes);
    let (o, at) = lemma_left_heard(h, cfg, run, units, k0, j, k, c);
    assert(o.len() <= run[k].hist.len() && o == run[k].hist.take(o.len() as int)) by {
        reveal(part_of);
    }
    let g = run[k].hist;
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    let w = led_of(run, units, k).0;
    let a = w.ls[w.who[c]].acts;
    assert(g[q] == o[q]);
    let x = choose|x: int| 0 <= x < n_cands() && #[trigger] bad_cand(p, run[j].route, None, x);
    let y = cand(p, x);
    if exists|c2: int| 0 <= c2 < n_cands() && c2 != x && #[trigger] cand(p, c2) == y {
        let c2 = choose|c2: int| 0 <= c2 < n_cands() && c2 != x && #[trigger] cand(p, c2) == y;
        lemma_twice(cfg, ls, g, o, a, at, q, x, c2);
    } else {
        assert(find_key(run[j].route.cids, y) is Some);
        let owner = lemma_left_owner(h, cfg, run, units, ls, k0, j, y);
        lemma_owned(h, cfg, ls, g, o, a, at, q, x, owner);
    }
}

/// The same excuses by the acts its life has, whole (`a`), among the lives with theirs (`ms`).
#[verifier::spinoff_prover]
pub proof fn lemma_left_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k0: int, j: int,
    k: int, c: ConnId, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        crate::strip::same_lives(ls, ms),
        k < units.len(),
        crate::redue::left_by(run, units, k0, j, k, c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.live.complete,
        crate::dropped::slot_sound(run[k].slots[c].q),
        ({
            let w = led_of(run, units, k).0;
            crate::strip::strip(a) == crate::strip::strip(w.ls[w.who[c]].acts)
        }),
    ensures
        id_draw_repeated(run[k].hist, cfg, a) || client_id_drawn(run[k].hist, ms, a),
{
    hide(server_ok_run);
    lemma_left_excused(h, cfg, run, units, ls, k0, j, k, c);
    let w = led_of(run, units, k).0;
    let b = w.ls[w.who[c]].acts;
    lemma_heard_strip(a);
    lemma_heard_strip(b);
    if id_draw_repeated(run[k].hist, cfg, b) {
        lemma_same_told(run[k].hist, cfg, b, a);
    } else {
        lemma_same_clients(run[k].hist, ls, ms, b, a);
    }
}

proof fn lemma_same_clients(g: Seq<Ev>, ls: Seq<Life>, ms: Seq<Life>, b: Seq<Act>, a: Seq<Act>)
    requires
        crate::strip::same_lives(ls, ms),
        client_id_drawn(g, ls, b),
        last_heard(a) == last_heard(b),
    ensures
        client_id_drawn(g, ms, a),
{
    reveal(client_id_drawn);
    reveal(crate::strip::same_lives);
    let at = last_heard(b)->0;
    let (q, c, p, n) = choose|q: int, c: int, p: Seq<u8>, n: int|
        #![trigger alive(g, ls, q).contains(n), cand(p, c)]
        tick_of(g, at) <= q < g.len() && g[q] is Rand && (p == crate::io::first_of(g[q]->Rand_bytes) || p == crate::io::second_of(g[q]->Rand_bytes))
            && 0 <= c < n_cands() && alive(g, ls, q).contains(n) && ls[n].odcid == cand(p, c);
    crate::blind::lemma_blind_ends(g, ls[n], ms[n]);
    assert(crate::strip::same_life(ls[n], ms[n]));
    assert(ls.len() == ms.len() && 0 <= n < ls.len());
    if ls[n].acts.len() == 0 {
        crate::strip::lemma_strip_len(ms[n].acts);
        assert(ls[n].acts =~= ms[n].acts);
    }
    assert(born(ms[n]) == born(ls[n]) && gone_by(ms[n], q) == gone_by(ls[n], q));
    reveal(crate::strip::same_life);
    assert(ms[n].odcid == ls[n].odcid);
    assert(vstd::set_lib::set_int_range(0, ms.len() as int).contains(n));
    assert(alive(g, ms, q).contains(n));
}

/// A turn's draw `g[q]`, after the last packet of `a`, held the first ID of life `n`, alive at it.
proof fn lemma_client_told(g: Seq<Ev>, o: Seq<Ev>, ls: Seq<Life>, a: Seq<Act>, at: int, q: int, x: int, n: int)
    requires
        o.len() <= g.len(),
        o == g.take(o.len() as int),
        turn_draw(o, q),
        0 <= at < o.len(),
        last_heard(a) == Some(at),
        0 <= x < n_cands(),
        alive(g, ls, q).contains(n),
        0 <= n < ls.len() && ls[n].odcid == cand(crate::io::first_of(g[q]->Rand_bytes), x),
    ensures
        client_id_drawn(g, ls, a),
{
    lemma_tick_turn(g, o, at, q);
    assert(g[q] == o[q]);
    reveal(client_id_drawn);
    let p = crate::io::first_of(g[q]->Rand_bytes);
    assert(alive(g, ls, q).contains(n) && ls[n].odcid == cand(p, x));
}

/// An event before the turn's end is of that turn's clock read or an earlier one.
proof fn lemma_tick_turn(g: Seq<Ev>, o: Seq<Ev>, at: int, q: int)
    requires
        o.len() <= g.len(),
        o == g.take(o.len() as int),
        turn_draw(o, q),
        0 <= at < o.len(),
    ensures
        tick_of(g, at) <= q,
{
    assert(g[q] == o[q] && g[q - 1] == o[q - 1]);
    assert forall|i: int| q < i < o.len() implies !(#[trigger] g[i] is Clock) by {
        assert(g[i] == o[i]);
    }
    if at < q {
        lemma_tick_low(g, at);
    } else if q > 1 {
        lemma_tick_from(g, q - 1, at);
    } else {
        lemma_tick_from(g, 0, at);
    }
}

} // verus!
