//! Two timer units of one turn both take their connection IDs from the draw's first pool, and either may take a spare of it. That they
//! never take one spare (`draws::timers_apart`) is a fact of the units; here it becomes one of the lives: each connection ID from a first
//! pool was a timer's (`spares_told`), so what a later timer of the turn is given no life has (`issued::spares_free`).
use vstd::prelude::*;

use crate::draws::*;
use crate::exact::*;
use crate::io::RAND_POOL;
use crate::issued::*;
use crate::theorem::*;

verus! {

/// Each connection ID of the lives at view `k` that is from a first pool was given to a timer that ran in the turn of its draw.
#[verifier::opaque]
pub open spec fn spares_told(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    let r = led_of(run, units, k);
    forall|j: int, n: int|
        0 <= j < r.0.ls.len() && #[trigger] issued(r.2, j, n) && (r.2.loc)(j, n).1 < RAND_POOL ==> exists|i: int|
            0 <= i < k && #[trigger] timer_made(run[i], units[i], run[k].hist, (r.2.loc)(j, n))
}

/// What the lives have from first pools, unit `k`, a timer, is not given.
#[verifier::spinoff_prover]
pub proof fn lemma_spares_free(run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: (int, int))
    requires
        draws_once(run, units),
        spares_told(run, units, k),
        0 <= k < units.len(),
        draws(units[k]) ==> drew_at(run[k].hist, units[k], at),
    ensures
        spares_free(run[k].hist, led_of(run, units, k).2, led_of(run, units, k).0.ls.len() as int, units[k], at),
{
    let (r, u, h) = (led_of(run, units, k), units[k], run[k].hist);
    if u is Timer {
        assert(turn_draw(h, at.0));
        assert forall|j: int, n: int, x: Seq<u8>|
            0 <= j < r.0.ls.len() && #[trigger] issued(r.2, j, n) && (r.2.loc)(j, n).0 == at.0 && (r.2.loc)(j, n).1 < RAND_POOL
                && #[trigger] quic::conn::rand_cids(u->Timer_rnd.conn).contains(x) implies !crate::master::id_made_at(h, x, (r.2.loc)(j, n)) by {
            reveal(spares_told);
            let y = (r.2.loc)(j, n);
            let i = choose|i: int| 0 <= i < k && #[trigger] timer_made(run[i], units[i], h, y);
            let c = choose|c: Seq<u8>| #[trigger] quic::conn::rand_cids(units[i]->Timer_rnd.conn).contains(c) && crate::master::id_made_at(h, c, y);
            if crate::master::id_made_at(h, x, y) {
                lemma_one_made(h, x, c, y);
                lemma_timers_apart(run, units, i, k, at.0, x);
            }
        }
    }
}

/// One unit on.
#[verifier::spinoff_prover]
pub proof fn lemma_spares_next(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        spares_told(run, units, k),
        0 <= k,
        run[k].hist.is_prefix_of(run[k + 1].hist),
        spares_on(
            run[k],
            units[k],
            led_of(run, units, k).2,
            led_of(run, units, k).0.ls.len() as int,
            led_of(run, units, k + 1).2,
            led_of(run, units, k + 1).0.ls.len() as int,
        ),
    ensures
        spares_told(run, units, k + 1),
{
    reveal(spares_told);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (h, h2) = (run[k].hist, run[k + 1].hist);
    assert forall|j: int, n: int| 0 <= j < r2.0.ls.len() && #[trigger] issued(r2.2, j, n) && (r2.2.loc)(j, n).1 < RAND_POOL implies exists|i: int|
        0 <= i < k + 1 && #[trigger] timer_made(run[i], units[i], h2, (r2.2.loc)(j, n)) by {
        let y = (r2.2.loc)(j, n);
        let i = if timer_made(run[k], units[k], h, y) {
            k
        } else {
            assert(issued(r.2, j, n));
            choose|i: int| 0 <= i < k && #[trigger] timer_made(run[i], units[i], h, y)
        };
        assert(timer_made(run[i], units[i], h, y));
        let c = choose|c: Seq<u8>| #[trigger] quic::conn::rand_cids(units[i]->Timer_rnd.conn).contains(c) && crate::master::id_made_at(h, c, y);
        lemma_made_later(h, h2, c, y);
        assert(timer_made(run[i], units[i], h2, y));
    }
}

/// The same of a longer run.
pub proof fn lemma_spares_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        spares_told(run0, units0, k),
        run0.is_prefix_of(run),
        units0.is_prefix_of(units),
        0 <= k <= units0.len() < run0.len(),
        led_of(run, units, k) == led_of(run0, units0, k),
    ensures
        spares_told(run, units, k),
{
    reveal(spares_told);
    let r = led_of(run, units, k);
    assert(run[k] == run0[k]);
    assert forall|j: int, n: int| 0 <= j < r.0.ls.len() && #[trigger] issued(r.2, j, n) && (r.2.loc)(j, n).1 < RAND_POOL implies exists|i: int|
        0 <= i < k && #[trigger] timer_made(run[i], units[i], run[k].hist, (r.2.loc)(j, n)) by {
        let i = choose|i: int| 0 <= i < k && #[trigger] timer_made(run0[i], units0[i], run0[k].hist, (r.2.loc)(j, n));
        assert(run[i] == run0[i] && units[i] == units0[i]);
        assert(timer_made(run[i], units[i], run[k].hist, (r.2.loc)(j, n)));
    }
}

} // verus!
