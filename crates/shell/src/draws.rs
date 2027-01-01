//! Each part of a random pool a run draws serves one unit (`draws_once`, a clause of `run_ok`): what one unit takes from it, no
//! other unit takes. So connection IDs aside (`drawn_pool` redraws those), two draws of the server are never the same bytes of
//! the operating system's.
//!
//! A turn draws once (`Ev::Rand`) and runs up to four units on it, each on a part of its own (`drew_at`): a due timer, the due
//! timer of the work's connection, the turn's work, then a timer again. `rank` orders the parts of all draws in the order the units take them.
use vstd::prelude::*;

use crate::theorem::*;

verus! {

/// Unit `u` takes a part of the turn's random pool.
pub open spec fn draws(u: Unit) -> bool {
    u is Datagram || u is Timer || u is Pump || u is Dropped
}

/// Unit `i` drew at `ks[i]`, each unit that draws after the ones before it, and all before rank `b`.
pub open spec fn taken_by(run: Seq<SpecServer>, units: Seq<Unit>, ks: Seq<(int, int)>, b: int) -> bool {
    &&& ks.len() == units.len()
    &&& forall|i: int| 0 <= i < units.len() && draws(#[trigger] units[i]) ==> drew_at(run[i].hist, units[i], ks[i]) && rank(ks[i]) < b
    &&& forall|i: int, j: int|
        0 <= i < j < units.len() && draws(#[trigger] units[i]) && draws(#[trigger] units[j]) ==> rank(ks[i]) < rank(ks[j])
}

/// No part of rank `b` or later was taken, and none twice.
#[verifier::opaque]
pub open spec fn taken(run: Seq<SpecServer>, units: Seq<Unit>, b: int) -> bool {
    exists|ks: Seq<(int, int)>| taken_by(run, units, ks, b)
}

/// No two units take the same part of a draw.
pub open spec fn draws_once(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    exists|b: int| taken(run, units, b)
}

/// The units from one run to a longer one draw nothing.
#[verifier::opaque]
pub open spec fn none_drew(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>) -> bool {
    forall|b: int| #[trigger] taken(run, units, b) ==> taken(run2, units2, b)
}

pub proof fn lemma_none_drew(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, b: int)
    requires
        none_drew(run, units, run2, units2),
        taken(run, units, b),
    ensures
        taken(run2, units2, b),
{
    reveal(none_drew);
}

pub proof fn lemma_none_drew_refl(run: Seq<SpecServer>, units: Seq<Unit>)
    ensures
        none_drew(run, units, run, units),
{
    reveal(none_drew);
}

pub proof fn lemma_none_drew_trans(
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    run3: Seq<SpecServer>,
    units3: Seq<Unit>,
)
    requires
        none_drew(run, units, run2, units2),
        none_drew(run2, units2, run3, units3),
    ensures
        none_drew(run, units, run3, units3),
{
    reveal(none_drew);
    assert forall|b: int| #[trigger] taken(run, units, b) implies taken(run3, units3, b) by {
        assert(taken(run2, units2, b));
    }
}

pub proof fn lemma_draws_none(run: Seq<SpecServer>)
    ensures
        taken(run, Seq::empty(), 0),
        draws_once(run, Seq::empty()),
{
    reveal(taken);
    assert(taken_by(run, Seq::empty(), Seq::empty(), 0));
    assert(taken(run, Seq::empty(), 0));
}

/// Parts are never given back.
pub proof fn lemma_taken_more(run: Seq<SpecServer>, units: Seq<Unit>, b: int, b2: int)
    requires
        taken(run, units, b),
        b <= b2,
    ensures
        taken(run, units, b2),
{
    reveal(taken);
    let ks = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
    assert(taken_by(run, units, ks, b2));
}

/// One more unit, on part `at`, which none had taken.
pub proof fn lemma_taken_unit(run: Seq<SpecServer>, units: Seq<Unit>, b: int, u: Unit, at: (int, int), new: SpecServer)
    requires
        run.len() == units.len() + 1,
        taken(run, units, b),
        b <= rank(at),
        drew_at(run.last().hist, u, at),
    ensures
        taken(run.push(new), units.push(u), rank(at) + 1),
{
    reveal(taken);
    let ks = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
    let (run2, units2, ks2) = (run.push(new), units.push(u), ks.push(at));
    let n = units.len() as int;
    assert forall|i: int| 0 <= i < units2.len() && draws(#[trigger] units2[i]) implies drew_at(run2[i].hist, units2[i], ks2[i]) && rank(ks2[i])
        < rank(at) + 1 by {
        if i < n {
            assert(units2[i] == units[i] && run2[i] == run[i] && ks2[i] == ks[i]);
        } else {
            assert(run2[i] == run.last());
        }
    }
    assert forall|i: int, j: int|
        0 <= i < j < units2.len() && draws(#[trigger] units2[i]) && draws(#[trigger] units2[j]) implies rank(ks2[i]) < rank(ks2[j]) by {
        assert(units2[i] == units[i] && ks2[i] == ks[i]);
        if j < n {
            assert(units2[j] == units[j] && ks2[j] == ks[j]);
        }
    }
    assert(taken_by(run2, units2, ks2, rank(at) + 1));
}

/// More units, none of which draws.
pub proof fn lemma_rest_drew(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>)
    requires
        run.len() == units.len() + 1 && run2.len() == units2.len() + 1 && units.len() <= units2.len(),
        run2.take(run.len() as int) == run,
        units2.take(units.len() as int) == units,
        forall|i: int| units.len() <= i < units2.len() ==> !draws(#[trigger] units2[i]),
    ensures
        none_drew(run, units, run2, units2),
{
    reveal(none_drew);
    reveal(taken);
    assert forall|b: int| #[trigger] taken(run, units, b) implies taken(run2, units2, b) by {
        let ks = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
        let ks2 = ks + Seq::new((units2.len() - units.len()) as nat, |i: int| (0int, 0int));
        assert forall|i: int| 0 <= i < units2.len() && draws(#[trigger] units2[i]) implies units2[i] == units[i] && run2[i] == run[i] && ks2[i]
            == ks[i] && i < units.len() by {
            assert(i < units.len());
            assert(units2.take(units.len() as int)[i] == units2[i] && run2.take(run.len() as int)[i] == run2[i]);
        }
        assert forall|i: int| 0 <= i < units2.len() && draws(#[trigger] units2[i]) implies drew_at(run2[i].hist, units2[i], ks2[i]) && rank(
            ks2[i],
        ) < b by {
            assert(draws(units[i]));
        }
        assert forall|i: int, j: int|
            0 <= i < j < units2.len() && draws(#[trigger] units2[i]) && draws(#[trigger] units2[j]) implies rank(ks2[i]) < rank(ks2[j]) by {
            assert(draws(units[i]) && draws(units[j]));
        }
        assert(taken_by(run2, units2, ks2, b));
    }
}

/// One more unit, which draws nothing.
pub proof fn lemma_taken_rest(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        !draws(u),
    ensures
        none_drew(run, units, run.push(new), units.push(u)),
{
    assert(run.push(new).take(run.len() as int) =~= run);
    assert(units.push(u).take(units.len() as int) =~= units);
    lemma_rest_drew(run, units, run.push(new), units.push(u));
}

/// What the units took lies in the history: the next event's parts are all free.
pub proof fn lemma_taken_before(run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        draws_once(run, units),
        forall|i: int| 0 <= i < units.len() ==> run[i].hist.len() <= (#[trigger] run[i + 1]).hist.len(),
    ensures
        taken(run, units, 4 * run.last().hist.len() as int),
{
    reveal(taken);
    let b = choose|b: int| taken(run, units, b);
    let ks = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
    assert forall|i: int| 0 <= i < units.len() && draws(#[trigger] units[i]) implies drew_at(run[i].hist, units[i], ks[i]) && rank(ks[i]) < 4
        * run.last().hist.len() by {
        lemma_len_up(run, units.len() as int, i);
    }
    assert(taken_by(run, units, ks, 4 * run.last().hist.len() as int));
}

/// The histories of a run only grow.
proof fn lemma_len_up(run: Seq<SpecServer>, n: int, i: int)
    requires
        run.len() == n + 1,
        0 <= i <= n,
        forall|i: int| 0 <= i < n ==> run[i].hist.len() <= (#[trigger] run[i + 1]).hist.len(),
    ensures
        run[i].hist.len() <= run.last().hist.len(),
    decreases n - i,
{
    if i < n {
        assert(run[i].hist.len() <= run[i + 1].hist.len());
        lemma_len_up(run, n, i + 1);
    }
}

// =====================================================================================================================
// The parts a run has taken, unit by unit
// =====================================================================================================================

/// `ks` are parts the units of a run took, in order.
pub open spec fn parts_taken(run: Seq<SpecServer>, units: Seq<Unit>, ks: Seq<(int, int)>) -> bool {
    exists|b: int| #[trigger] taken_by(run, units, ks, b)
}

/// The part each unit of a run took.
pub open spec fn parts_of(run: Seq<SpecServer>, units: Seq<Unit>) -> Seq<(int, int)> {
    choose|ks: Seq<(int, int)>| #[trigger] parts_taken(run, units, ks)
}

/// The rank below which the units before `k` drew.
pub open spec fn taken_to(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else if draws(units[k - 1]) {
        rank(parts_of(run, units)[k - 1]) + 1
    } else {
        taken_to(run, units, k - 1)
    }
}

proof fn lemma_taken_last(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        0 <= k,
    ensures
        taken_to(run, units, k) == 0 || exists|m: int|
            0 <= m < k && draws(#[trigger] units[m]) && taken_to(run, units, k) == rank(parts_of(run, units)[m]) + 1,
    decreases k,
{
    if k > 0 && !draws(units[k - 1]) {
        lemma_taken_last(run, units, k - 1);
    } else if k > 0 {
        assert(draws(units[k - 1]));
    }
}

/// Unit `k` draws after the units before it.
pub proof fn lemma_taken_to(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        draws_once(run, units),
        0 <= k < units.len(),
    ensures
        draws(units[k]) ==> drew_at(run[k].hist, units[k], parts_of(run, units)[k]) && taken_to(run, units, k) <= rank(
            parts_of(run, units)[k],
        ),
{
    reveal(taken);
    let b = choose|b: int| taken(run, units, b);
    let ks0 = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
    assert(taken_by(run, units, ks0, b));
    assert(parts_taken(run, units, ks0));
    let ks = parts_of(run, units);
    assert(parts_taken(run, units, ks));
    let b2 = choose|b2: int| #[trigger] taken_by(run, units, ks, b2);
    assert(taken_by(run, units, ks, b2));
    lemma_taken_last(run, units, k);
}

// =====================================================================================================================
// Within one turn: what is left of its draw
// =====================================================================================================================

/// `h2` is `h` and events of the same turn: neither a clock read nor a draw.
pub open spec fn turn_on(h: Seq<Ev>, h2: Seq<Ev>) -> bool {
    &&& h.len() <= h2.len() && h2.take(h.len() as int) == h
    &&& forall|i: int| h.len() <= i < h2.len() ==> !(#[trigger] h2[i] is Rand) && !(h2[i] is Clock)
}

/// `turn_on`, and no datagram taken.
pub open spec fn quiet_on(h: Seq<Ev>, h2: Seq<Ev>) -> bool {
    turn_on(h, h2) && forall|i: int| h.len() <= i < h2.len() ==> !(#[trigger] h2[i] is Recv)
}

/// `h[q]` is the turn's draw and the units so far took its parts below `z`: `m` is its second pool, while the work is to come
/// (`z < 3`), and `p` its first, with connection IDs redrawn once a timer ran on it (`z > 0`).
pub open spec fn draw_by(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, q: int, z: int, p: Seq<u8>, m: Seq<u8>) -> bool {
    &&& z < 3 ==> half_at(h, q, false, m)
    &&& taken(run, units, 4 * q + z)
    &&& if z == 0 {
        half_at(h, q, true, p)
    } else {
        exists|p0: Seq<u8>| half_at(h, q, true, p0) && #[trigger] drawn_pool(p, p0)
    }
}

/// `draw_by` for the turn's draw, wherever it is.
#[verifier::opaque]
pub open spec fn at_draw(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, z: int, p: Seq<u8>, m: Seq<u8>) -> bool {
    exists|q: int| #[trigger] draw_by(h, run, units, q, z, p, m)
}

/// From one run to a longer one the turn's draw is where it was, and no more of it is taken.
#[verifier::opaque]
pub open spec fn draw_kept(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, h2: Seq<Ev>, run2: Seq<SpecServer>, units2: Seq<Unit>) -> bool {
    quiet_on(h, h2) && none_drew(run, units, run2, units2)
}

pub proof fn lemma_quiet_sent(h: Seq<Ev>, h2: Seq<Ev>)
    requires
        h.len() <= h2.len() && h2.take(h.len() as int) == h,
        crate::compose::all_sent(h2, h.len() as int, h2.len() as int),
    ensures
        quiet_on(h, h2),
{
}

/// `p` is the turn's first pool as it was drawn.
#[verifier::opaque]
pub open spec fn as_drawn(h: Seq<Ev>, p: Seq<u8>) -> bool {
    exists|q: int| #[trigger] half_at(h, q, true, p)
}

/// It stays so while the turn lasts.
pub proof fn lemma_as_drawn_on(h: Seq<Ev>, h2: Seq<Ev>, p: Seq<u8>)
    requires
        turn_on(h, h2),
        as_drawn(h, p),
    ensures
        as_drawn(h2, p),
{
    reveal(as_drawn);
    let q = choose|q: int| #[trigger] half_at(h, q, true, p);
    lemma_half_on(h, h2, q, true, p);
}

/// The first pool as drawn is the one the turn's draw is kept by (`draw_by`): a history has one turn's draw.
pub proof fn lemma_as_drawn_one(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, p: Seq<u8>, m: Seq<u8>)
    requires
        at_draw(h, run, units, 2, p, m),
        as_drawn(h, p),
    ensures
        exists|q: int| #[trigger] half_at(h, q, true, p) && taken(run, units, 4 * q + 2),
{
    reveal(as_drawn);
    reveal(at_draw);
    let q = choose|q: int| #[trigger] draw_by(h, run, units, q, 2, p, m);
    let q2 = choose|q: int| #[trigger] half_at(h, q, true, p);
    let p0 = choose|p0: Seq<u8>| half_at(h, q, true, p0) && #[trigger] drawn_pool(p, p0);
    assert(q == q2) by {
        if q < q2 {
            assert(h[q2] is Rand);
        }
        if q2 < q {
            assert(h[q] is Rand);
        }
    }
    assert(half_at(h, q, true, p));
}

proof fn lemma_half_on(h: Seq<Ev>, h2: Seq<Ev>, q: int, first: bool, p: Seq<u8>)
    requires
        turn_on(h, h2),
        first || quiet_on(h, h2),
        half_at(h, q, first, p),
    ensures
        half_at(h2, q, first, p),
{
    assert(h2.take(h.len() as int)[q] == h2[q]);
    assert(h2.take(q) =~= h.take(q)) by {
        assert forall|i: int| 0 <= i < q implies h2[i] == h[i] by {
            assert(h2.take(h.len() as int)[i] == h2[i]);
        }
    }
    assert forall|i: int| q < i < h2.len() implies !(#[trigger] h2[i] is Rand) && !(h2[i] is Clock) by {
        if i < h.len() {
            assert(h2.take(h.len() as int)[i] == h2[i]);
        }
    }
    if !first {
        assert forall|i: int| q < i < h2.len() implies !(#[trigger] h2[i] is Recv) by {
            if i < h.len() {
                assert(h2.take(h.len() as int)[i] == h2[i]);
            }
        }
    }
}

pub proof fn lemma_drawn_refl(p: Seq<u8>)
    requires
        p.len() == crate::io::RAND_POOL,
    ensures
        drawn_pool(p, p),
{
    assert forall|j: int| 0 <= j < N_RANGES implies #[trigger] spared(p, j, cand(p, j)) by {
        assert(cand(p, j) == cand(p, j));
    }
    assert forall|j: int, c: int| 0 <= j < c < N_RANGES && #[trigger] cand(p, j) == #[trigger] cand(p, c) implies pool_repeats(p, cand(p, j)) by {
        assert(0 <= j < n_cands() && 0 <= c < n_cands());
    }
}

/// The turn's draw, just recorded.
pub proof fn lemma_draw_start(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, p: Seq<u8>, m: Seq<u8>)
    requires
        h.len() > 1 && h[h.len() - 2] is Clock,
        h.last() == (Ev::Rand { bytes: p + m }),
        p.len() == crate::io::RAND_POOL && m.len() == crate::io::RAND_POOL,
        taken(run, units, 4 * (h.len() - 1)),
    ensures
        at_draw(h, run, units, 0, p, m),
{
    reveal(at_draw);
    let q = h.len() - 1;
    assert(crate::io::first_of(p + m) =~= p);
    assert(crate::io::second_of(p + m) =~= m);
    assert(draw_by(h, run, units, q, 0, p, m));
}

/// What `at_draw` says of the history.
pub proof fn lemma_draw_seen(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, z: int, p: Seq<u8>, m: Seq<u8>)
    requires
        at_draw(h, run, units, z, p, m),
    ensures
        clock_read(h),
        z < 3 ==> pool_drawn(h, m) && work_pool(h, m) && m.len() == crate::io::RAND_POOL,
        z == 0 ==> pool_drawn(h, p),
        p.len() == crate::io::RAND_POOL,
{
    reveal(at_draw);
    let q = choose|q: int| #[trigger] draw_by(h, run, units, q, z, p, m);
    assert(h[q - 1] is Clock);
}

/// Steps that draw nothing keep the draw; what is left of it may be given up (`z2`), and `p` be redrawn with it (`p2`).
pub proof fn lemma_draw_on(
    h: Seq<Ev>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    h2: Seq<Ev>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    z: int,
    z2: int,
    p: Seq<u8>,
    p2: Seq<u8>,
    m: Seq<u8>,
)
    requires
        at_draw(h, run, units, z, p, m),
        draw_kept(h, run, units, h2, run2, units2),
        0 <= z <= z2,
        if z == 0 && z2 > 0 {
            drawn_pool(p2, p)
        } else {
            p2 == p
        },
    ensures
        at_draw(h2, run2, units2, z2, p2, m),
{
    reveal(at_draw);
    reveal(draw_kept);
    let q = choose|q: int| #[trigger] draw_by(h, run, units, q, z, p, m);
    if z2 < 3 {
        lemma_half_on(h, h2, q, false, m);
    }
    lemma_none_drew(run, units, run2, units2, 4 * q + z);
    lemma_taken_more(run2, units2, 4 * q + z, 4 * q + z2);
    if z == 0 {
        lemma_half_on(h, h2, q, true, p);
    } else {
        let p0 = choose|p0: Seq<u8>| half_at(h, q, true, p0) && #[trigger] drawn_pool(p, p0);
        lemma_half_on(h, h2, q, true, p0);
        assert(half_at(h2, q, true, p0) && drawn_pool(p2, p0));
    }
    assert(draw_by(h2, run2, units2, q, z2, p2, m));
}

/// The work put off, its datagram taken unread: its part of the draw is given up.
pub proof fn lemma_draw_drop(
    h: Seq<Ev>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    h2: Seq<Ev>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    p: Seq<u8>,
    m: Seq<u8>,
)
    requires
        at_draw(h, run, units, 2, p, m),
        turn_on(h, h2),
        none_drew(run, units, run2, units2),
    ensures
        at_draw(h2, run2, units2, 3, p, m),
{
    reveal(at_draw);
    let q = choose|q: int| #[trigger] draw_by(h, run, units, q, 2, p, m);
    lemma_none_drew(run, units, run2, units2, 4 * q + 2);
    lemma_taken_more(run2, units2, 4 * q + 2, 4 * q + 3);
    let p0 = choose|p0: Seq<u8>| half_at(h, q, true, p0) && #[trigger] drawn_pool(p, p0);
    lemma_half_on(h, h2, q, true, p0);
    assert(half_at(h2, q, true, p0) && drawn_pool(p, p0));
    assert(draw_by(h2, run2, units2, q, 3, p, m));
}

/// A unit runs on part `y` of the draw, not yet taken, and `p2` is what it left of the first pool.
pub proof fn lemma_draw_unit(
    h: Seq<Ev>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    z: int,
    p: Seq<u8>,
    m: Seq<u8>,
    u: Unit,
    y: int,
    p2: Seq<u8>,
    m2: Seq<u8>,
    new: SpecServer,
)
    requires
        run.len() == units.len() + 1 && run.last().hist == h,
        at_draw(h, run, units, z, p, m),
        turn_on(h, new.hist),
        y == 0 || y == 3 ==> quiet_on(h, new.hist),
        0 <= z <= part_ord(y),
        match u {
            Unit::Datagram { rnd, .. } => y == 1 && z == 2 && p2 == p && rest_kept(m2, m) && rnd == crate::io::rand_of(m2),
            Unit::Pump { rnd, .. } => y == 1 && z == 2 && p2 == p && drawn_pool(m2, m) && rnd == crate::io::rand_of(m2),
            Unit::Dropped { pool, .. } => y == 1 && z == 2 && p2 == p && pool == m,
            Unit::Timer { rnd, .. } => if y == 0 {
                drawn_pool(p2, p) && rnd.conn == p2.subrange(0, quic::conn::RAND_LEN as int)
            } else {
                (y == 2 || y == 3) && z > 0 && p2 == p && rnd.conn == p.subrange(timer_off(y), timer_off(y) + quic::conn::RAND_LEN)
            },
            _ => false,
        },
    ensures
        clock_read(h),
        exists|at: (int, int)| #[trigger] drew_at(h, u, at),
        y == 1 ==> work_pool(h, m),
        draws_once(run.push(new), units.push(u)),
        at_draw(new.hist, run.push(new), units.push(u), part_ord(y) + 1, p2, m),
{
    lemma_draw_seen(h, run, units, z, p, m);
    reveal(at_draw);
    let q = choose|q: int| #[trigger] draw_by(h, run, units, q, z, p, m);
    let at = (q, y);
    let p0 = if z == 0 {
        p
    } else {
        choose|p0: Seq<u8>| half_at(h, q, true, p0) && #[trigger] drawn_pool(p, p0)
    };
    assert(half_at(h, q, true, p0) && drawn_pool(p2, p0));
    assert(drew_at(h, u, at)) by {
        if y == 1 {
            assert(half_at(h, q, false, m));
            assert(u is Datagram ==> rest_kept(m2, m));
            assert(u is Pump ==> drawn_pool(m2, m));
        }
    }
    lemma_taken_unit(run, units, 4 * q + z, u, at, new);
    if y == 0 || y == 3 {
        lemma_half_on(h, new.hist, q, false, m);
    }
    lemma_half_on(h, new.hist, q, true, p0);
    assert(draw_by(new.hist, run.push(new), units.push(u), q, part_ord(y) + 1, p2, m));
}

pub proof fn lemma_kept_draw(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, h2: Seq<Ev>, run2: Seq<SpecServer>, units2: Seq<Unit>)
    requires
        quiet_on(h, h2),
        none_drew(run, units, run2, units2),
    ensures
        draw_kept(h, run, units, h2, run2, units2),
{
    reveal(draw_kept);
}

} // verus!
