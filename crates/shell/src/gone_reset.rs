//! A connection that a Stateless Reset ended (RFC 9000 §10.3.1): the unit whose datagram added the `Act::Reset` took it from open to
//! draining. So one unit ended it, and what it is kept until was set there (`gone_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::lemma_added_reset;
use crate::exact::*;
use crate::gone_kept::ends_unit;
use crate::gone_told::{lemma_shut_alone, lemma_who_back};
use crate::lives::*;
use crate::master::*;
use crate::slept::{lemma_quiet_on, shut_at};
use crate::theorem::*;
use crate::wrote::*;
use quic::route::ConnId;

verus! {

/// The unit that added the `Reset` is the one that began the draining period.
#[verifier::spinoff_prover]
proof fn lemma_reset_new(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, c: ConnId, i: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        world_ok(new, w2),
        acts_next(old, u, new, w).ls.len() == w2.ls.len() && acts_next(old, u, new, w).who == w2.who,
        acts_next(old, u, new, w).ls[j].acts == w2.ls[j].acts,
        w2.who.contains_key(c) && w2.who[c] == j,
        0 <= j < w2.ls.len(),
        0 <= i < w2.ls[j].acts.len(),
        w2.ls[j].acts[i] is Reset,
        !(j < w.ls.len() && i < w.ls[j].acts.len()),
    ensures
        old.slots.contains_key(c) && old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Draining,
{
    let d = lemma_added_reset(old, u, new, w, j, i);
    let z = acts_next(old, u, new, w);
    assert(z.who == moved_next(old, u, new, w).who) by {
        reveal(acts_next);
    }
    assert(d == c) by {
        assert(w2.who.contains_key(d) && w2.who[d] == j);
    }
    assert(old.slots.contains_key(c)) by {
        assert(conn_in(old, c) is Some);
    }
    assert(new.slots.contains_key(c)) by {
        assert(w2.who.dom().contains(c));
    }
}

/// The life that slot `c` leads at view `n` has a reset: at some unit before, `c` was open and then drained.
#[verifier::spinoff_prover]
proof fn lemma_reset_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n <= units.len(),
        led_of(run, units, n).0.who.contains_key(c),
        was_reset(led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts),
    ensures
        0 <= k < n,
        run[k].slots.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k + 1].slots.contains_key(c) && run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, n).0.who[c],
    decreases n,
{
    hide(server_ok_run);
    if n == 0 {
        assert(false);
        0
    } else {
        let (r, r2) = (led_of(run, units, n - 1), led_of(run, units, n));
        let (old, u, new, at) = (run[n - 1], units[n - 1], run[n], place_of(run, units, n - 1));
        lemma_led_step(h, cfg, run, units, n - 1);
        assert(r2 == led_next(old, u, new, at, r));
        let (w, w2, z) = (r.0, r2.0, acts_next(old, u, new, r.0));
        assert(z.ls.len() == w2.ls.len() && z.who == w2.who) by {
            reveal(led_next);
        }
        let j = w2.who[c];
        assert(w2.who.contains_key(c) && 0 <= j < w2.ls.len()) by {
            assert(world_ok(new, w2));
        }
        assert(z.ls[j].acts == w2.ls[j].acts) by {
            reveal(led_next);
        }
        let i = choose|i: int| 0 <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Reset;
        if j < w.ls.len() && i < w.ls[j].acts.len() {
            assert(w.ls[j].acts[i] is Reset) by {
                assert(life_grows(w.ls[j], w2.ls[j]));
                assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[i] == w.ls[j].acts[i]);
            }
            lemma_who_led(old, u, new, at, r, j, c);
            lemma_reset_at(h, cfg, run, units, n - 1, c)
        } else {
            lemma_reset_new(old, u, new, w, w2, j, c, i);
            n - 1
        }
    }
}

/// The slot that leads life `j` after a unit led it before.
proof fn lemma_who_led(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int, d: ConnId)
    requires
        world_ok(old, r.0),
        0 <= j < r.0.ls.len(),
        led_next(old, u, new, at, r).0.who.contains_key(d),
        led_next(old, u, new, at, r).0.who[d] == j,
    ensures
        r.0.who.contains_key(d),
        r.0.who[d] == j,
{
    reveal(led_next);
    reveal(acts_next);
    reveal(moved_next);
}

/// The unit that ended a connection that a reset ended took it to draining.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_drains(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        was_reset(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
    ensures
        run[m + 1].slots.contains_key(c) && run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining,
{
    hide(server_ok_run);
    let k = lemma_reset_at(h, cfg, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    if k > m {
        lemma_who_back(h, cfg, run, units, m + 1, i, c);
        assert(crate::gone::stays(run, c, k, i)) by {
            assert forall|x: int| k <= x <= i implies (#[trigger] run[x]).slots.contains_key(c) by {
                assert(crate::gone::stays(run, c, m + 1, i));
            }
        }
        lemma_who_back(h, cfg, run, units, k, i, c);
        lemma_led_step(h, cfg, run, units, m);
        lemma_shut_alone(run[m + 1], led_of(run, units, m + 1).0, c);
        lemma_quiet_on(h, cfg, run, units, m + 1, k, j);
        assert(false);
    }
    if k < m {
        assert(crate::gone::stays(run, c, m, i)) by {
            assert forall|x: int| m <= x <= i implies (#[trigger] run[x]).slots.contains_key(c) by {
                if x > m {
                    assert(crate::gone::stays(run, c, m + 1, i));
                }
            }
        }
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_led_step(h, cfg, run, units, k);
        let w = led_of(run, units, k + 1).0;
        lemma_shut_alone(run[k + 1], w, c);
        lemma_quiet_on(h, cfg, run, units, k + 1, m, j);
        assert(false);
    }
}

} // verus!
