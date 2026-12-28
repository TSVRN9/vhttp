//! Each part of a random pool a run draws serves one unit (`draws_once`, a clause of `run_ok`): what one unit takes from it, no
//! other unit takes. So connection IDs aside (`drawn_pool` redraws those), two draws of the server are never the same bytes of
//! the operating system's.
//!
//! A turn draws once (`Ev::Rand`) and runs up to three units on it, each on a part of its own (`drew_at`): a due timer, the
//! turn's work, then that timer again. `rank` orders the parts of all draws in the order the units take them. The two timer units
//! share the first pool's spares: the second runs on the pool as the first left it, whose connection IDs all differ (`timers_apart`).
use vstd::prelude::*;

use crate::theorem::*;
use quic::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]
use quic::conn::rand_cids;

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

/// The histories `a` and `b` end in one turn, by its draw.
pub open spec fn same_draw(a: Seq<Ev>, b: Seq<Ev>) -> bool {
    exists|q: int| #[trigger] turn_draw(a, q) && turn_draw(b, q)
}

/// Random inputs `a` and `b` of two timers give no connection ID in common.
pub open spec fn cids_apart(a: Seq<u8>, b: Seq<u8>) -> bool {
    forall|x: Seq<u8>| !(#[trigger] rand_cids(a).contains(x) && rand_cids(b).contains(x))
}

/// No two timers of one turn were given a connection ID in common: a spare that one of them took, the other did not.
pub open spec fn timers_apart(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < units.len() && (#[trigger] units[i]) is Timer && (#[trigger] units[j]) is Timer && same_draw(run[i].hist, run[j].hist)
            ==> cids_apart(units[i]->Timer_rnd.conn, units[j]->Timer_rnd.conn)
}

/// No part of rank `b` or later was taken, and none twice, nor a spare by two timers.
#[verifier::opaque]
pub open spec fn taken(run: Seq<SpecServer>, units: Seq<Unit>, b: int) -> bool {
    &&& exists|ks: Seq<(int, int)>| taken_by(run, units, ks, b)
    &&& timers_apart(run, units)
}

/// The part of pool `p` that a timer served again in the turn runs on.
pub open spec fn second_part(p: Seq<u8>) -> Seq<u8> {
    p.subrange(RAND_LEN as int, 2 * RAND_LEN as int)
}

/// While the timer may yet be served again (`z < 3`), on the second part of `p`: the timer that ran on the draw `h[q]` was given none of
/// the connection IDs there, and none ran before the first part was taken.
pub open spec fn timers_by(run: Seq<SpecServer>, units: Seq<Unit>, q: int, z: int, p: Seq<u8>) -> bool {
    z < 3 ==> forall|i: int|
        0 <= i < units.len() && (#[trigger] units[i]) is Timer && turn_draw(run[i].hist, q) ==> z > 0 && cids_apart(
            units[i]->Timer_rnd.conn,
            second_part(p),
        )
}

/// No two units take the same part of a draw.
pub open spec fn draws_once(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    exists|b: int| taken(run, units, b)
}

/// The units from one run to a longer one draw nothing.
#[verifier::opaque]
pub open spec fn none_drew(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>) -> bool {
    &&& forall|b: int| #[trigger] taken(run, units, b) ==> taken(run2, units2, b)
    &&& forall|q: int, z: int, p: Seq<u8>| #[trigger] timers_by(run, units, q, z, p) ==> timers_by(run2, units2, q, z, p)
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

proof fn lemma_timers_kept(run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, q: int, z: int, p: Seq<u8>)
    requires
        none_drew(run, units, run2, units2),
        timers_by(run, units, q, z, p),
    ensures
        timers_by(run2, units2, q, z, p),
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
    assert forall|q: int, z: int, p: Seq<u8>| #[trigger] timers_by(run, units, q, z, p) implies timers_by(run3, units3, q, z, p) by {
        assert(timers_by(run2, units2, q, z, p));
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
        u is Timer ==> forall|i: int|
            0 <= i < units.len() && (#[trigger] units[i]) is Timer && same_draw(run[i].hist, run.last().hist) ==> cids_apart(
                units[i]->Timer_rnd.conn,
                u->Timer_rnd.conn,
            ),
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
    assert forall|i: int, j: int|
        0 <= i < j < units2.len() && (#[trigger] units2[i]) is Timer && (#[trigger] units2[j]) is Timer && same_draw(run2[i].hist, run2[j].hist)
            implies cids_apart(units2[i]->Timer_rnd.conn, units2[j]->Timer_rnd.conn) by {
        assert(units2[i] == units[i] && run2[i] == run[i]);
        if j < n {
            assert(units2[j] == units[j] && run2[j] == run[j]);
        } else {
            assert(run2[j] == run.last());
        }
    }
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
    assert forall|i: int| 0 <= i < units2.len() && (#[trigger] units2[i]) is Timer implies i < units.len() && units2[i] == units[i] && run2[i]
        == run[i] by {
        assert(!(i >= units.len())) by {
            if i >= units.len() {
                assert(!draws(units2[i]));
            }
        }
        assert(units2.take(units.len() as int)[i] == units2[i] && run2.take(run.len() as int)[i] == run2[i]);
    }
    assert forall|q: int, z: int, p: Seq<u8>| #[trigger] timers_by(run, units, q, z, p) implies timers_by(run2, units2, q, z, p) by {}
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
        assert(timers_apart(run2, units2)) by {
            assert forall|i: int, j: int|
                0 <= i < j < units2.len() && (#[trigger] units2[i]) is Timer && (#[trigger] units2[j]) is Timer && same_draw(
                    run2[i].hist,
                    run2[j].hist,
                ) implies cids_apart(units2[i]->Timer_rnd.conn, units2[j]->Timer_rnd.conn) by {
                assert(units[i] is Timer && units[j] is Timer);
            }
        }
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
        taken(run, units, 3 * run.last().hist.len() as int),
{
    reveal(taken);
    let b = choose|b: int| taken(run, units, b);
    let ks = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
    assert forall|i: int| 0 <= i < units.len() && draws(#[trigger] units[i]) implies drew_at(run[i].hist, units[i], ks[i]) && rank(ks[i]) < 3
        * run.last().hist.len() by {
        lemma_len_up(run, units.len() as int, i);
    }
    assert(taken_by(run, units, ks, 3 * run.last().hist.len() as int));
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

/// A connection ID that timer `i` was given, timer `j` of the same turn was not.
pub proof fn lemma_timers_apart(run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, q: int, x: Seq<u8>)
    requires
        draws_once(run, units),
        0 <= i < j < units.len(),
        units[i] is Timer && units[j] is Timer,
        turn_draw(run[i].hist, q) && turn_draw(run[j].hist, q),
        rand_cids(units[i]->Timer_rnd.conn).contains(x),
    ensures
        !rand_cids(units[j]->Timer_rnd.conn).contains(x),
{
    reveal(taken);
    assert(same_draw(run[i].hist, run[j].hist));
    assert(cids_apart(units[i]->Timer_rnd.conn, units[j]->Timer_rnd.conn));
}

/// The two parts for timers of a pool whose connection IDs are fresh have none in common.
pub proof fn lemma_parts_apart(p: Seq<u8>, t: quic::route::SpecTable, od: Option<Seq<u8>>)
    requires
        p.len() == crate::io::RAND_POOL,
        fresh_pool(p, t, od),
    ensures
        cids_apart(p.subrange(0, RAND_LEN as int), second_part(p)),
{
    let (a, b) = (p.subrange(0, RAND_LEN as int), second_part(p));
    assert forall|x: Seq<u8>| !(#[trigger] rand_cids(a).contains(x) && rand_cids(b).contains(x)) by {
        if rand_cids(a).contains(x) && rand_cids(b).contains(x) {
            let i = choose|i: int| 0 <= i < rand_cids(a).len() && rand_cids(a)[i] == x;
            let j = choose|j: int| 0 <= j < rand_cids(b).len() && rand_cids(b)[j] == x;
            crate::drawn::lemma_timer_cid(p, false, i);
            crate::drawn::lemma_timer_cid(p, true, j);
            assert(cand(p, i) == x && cand(p, j + 4) == x);
            assert(cand(p, i) != cand(p, j + 4));
        }
    }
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
/// (`z < 2`), and `p` its first, with connection IDs redrawn once a timer ran on it (`z > 0`).
pub open spec fn draw_by(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, q: int, z: int, p: Seq<u8>, m: Seq<u8>) -> bool {
    &&& z < 2 ==> half_at(h, q, false, m)
    &&& taken(run, units, 3 * q + z)
    &&& timers_by(run, units, q, z, p)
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
}

/// The turn's draw, just recorded.
pub proof fn lemma_draw_start(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, p: Seq<u8>, m: Seq<u8>)
    requires
        h.len() > 1 && h[h.len() - 2] is Clock,
        h.last() == (Ev::Rand { bytes: p + m }),
        p.len() == crate::io::RAND_POOL && m.len() == crate::io::RAND_POOL,
        taken(run, units, 3 * (h.len() - 1)),
    ensures
        at_draw(h, run, units, 0, p, m),
{
    reveal(at_draw);
    let q = h.len() - 1;
    assert(crate::io::first_of(p + m) =~= p);
    assert(crate::io::second_of(p + m) =~= m);
    assert(timers_by(run, units, q, 0, p)) by {
        reveal(taken);
        let b = 3 * q;
        assert(taken(run, units, b));
        let ks = choose|ks: Seq<(int, int)>| taken_by(run, units, ks, b);
        assert forall|i: int| 0 <= i < units.len() && (#[trigger] units[i]) is Timer && turn_draw(run[i].hist, q) implies false by {
            assert(draws(units[i]));
            assert(drew_at(run[i].hist, units[i], ks[i]) && rank(ks[i]) < 3 * q);
            assert(turn_draw(run[i].hist, ks[i].0));
        }
    }
    assert(draw_by(h, run, units, q, 0, p, m));
}

/// What `at_draw` says of the history.
pub proof fn lemma_draw_seen(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, z: int, p: Seq<u8>, m: Seq<u8>)
    requires
        at_draw(h, run, units, z, p, m),
    ensures
        clock_read(h),
        z < 2 ==> pool_drawn(h, m) && work_pool(h, m) && m.len() == crate::io::RAND_POOL,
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
    if z2 < 2 {
        lemma_half_on(h, h2, q, false, m);
    }
    lemma_none_drew(run, units, run2, units2, 3 * q + z);
    lemma_timers_kept(run, units, run2, units2, q, z, p);
    lemma_taken_more(run2, units2, 3 * q + z, 3 * q + z2);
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
        at_draw(h, run, units, 1, p, m),
        turn_on(h, h2),
        none_drew(run, units, run2, units2),
    ensures
        at_draw(h2, run2, units2, 2, p, m),
{
    reveal(at_draw);
    let q = choose|q: int| #[trigger] draw_by(h, run, units, q, 1, p, m);
    lemma_none_drew(run, units, run2, units2, 3 * q + 1);
    lemma_timers_kept(run, units, run2, units2, q, 1, p);
    lemma_taken_more(run2, units2, 3 * q + 1, 3 * q + 2);
    let p0 = choose|p0: Seq<u8>| half_at(h, q, true, p0) && #[trigger] drawn_pool(p, p0);
    lemma_half_on(h, h2, q, true, p0);
    assert(half_at(h2, q, true, p0) && drawn_pool(p, p0));
    assert(draw_by(h2, run2, units2, q, 2, p, m));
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
        y == 0 ==> quiet_on(h, new.hist),
        0 <= z <= y,
        match u {
            Unit::Datagram { rnd, .. } | Unit::Pump { rnd, .. } => y == 1 && z == 1 && p2 == p && drawn_pool(m2, m)
                && rnd == crate::io::rand_of(m2),
            Unit::Dropped { pool, .. } => y == 1 && z == 1 && p2 == p && pool == m,
            Unit::Timer { rnd, .. } => if y == 0 {
                drawn_pool(p2, p) && rnd.conn == p2.subrange(0, quic::conn::RAND_LEN as int) && cids_apart(rnd.conn, second_part(p2))
            } else {
                y == 2 && z > 0 && p2 == p && rnd.conn == p.subrange(quic::conn::RAND_LEN as int, 2 * quic::conn::RAND_LEN as int)
            },
            _ => false,
        },
    ensures
        clock_read(h),
        exists|at: (int, int)| #[trigger] drew_at(h, u, at),
        draws_once(run.push(new), units.push(u)),
        at_draw(new.hist, run.push(new), units.push(u), y + 1, p2, m),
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
            assert(!(u is Dropped) ==> drawn_pool(m2, m));
        }
    }
    assert forall|i: int| 0 <= i < units.len() && u is Timer && (#[trigger] units[i]) is Timer && same_draw(run[i].hist, h) implies cids_apart(
        units[i]->Timer_rnd.conn,
        u->Timer_rnd.conn,
    ) by {
        let x = choose|x: int| #[trigger] turn_draw(run[i].hist, x) && turn_draw(h, x);
        assert(x == q);
    }
    lemma_taken_unit(run, units, 3 * q + z, u, at, new);
    assert(timers_by(run.push(new), units.push(u), q, y + 1, p2)) by {
        let (run2, units2) = (run.push(new), units.push(u));
        assert forall|i: int| y < 2 && 0 <= i < units2.len() && (#[trigger] units2[i]) is Timer && turn_draw(run2[i].hist, q) implies cids_apart(
            units2[i]->Timer_rnd.conn,
            second_part(p2),
        ) by {
            if i < units.len() {
                assert(units2[i] == units[i] && run2[i] == run[i]);
            }
        }
    }
    if y == 0 {
        lemma_half_on(h, new.hist, q, false, m);
    }
    lemma_half_on(h, new.hist, q, true, p0);
    assert(draw_by(new.hist, run.push(new), units.push(u), q, y + 1, p2, m));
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
