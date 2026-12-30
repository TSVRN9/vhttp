//! The lives that `exact::led_of` folds hold no act of loss recovery (`strip::is_rec`), so what `woven.rs` puts in is all there is of
//! them; and the whole lives account for the history as they do.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::beside::accounts_beside;
use crate::blind::*;
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::fed_once::lemma_pumped;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::route::{ConnId, SpecRoute};
use quictls::glue::TlsCall;

verus! {

#[verifier::opaque]
pub open spec fn all_plain(ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> #[trigger] plain_acts(ls[j].acts)
}

proof fn lemma_log_plain(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        plain_acts(log_acts(log, n, k, at, r, m)),
    decreases k,
{
    reveal(plain_acts);
    if !(k <= n || k <= 0) {
        lemma_log_plain(log, n, k - 1, at, r, m);
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        assert forall|i: int| 0 <= i < ys.len() implies !is_rec(#[trigger] ys[i]) by {
            if i < xs.len() {
                assert(ys[i] == xs[i]);
            }
        }
    }
}

/// One life does `xs`.
proof fn lemma_more_plain(ls: Seq<Life>, j: int, xs: Seq<Act>)
    requires
        all_plain(ls),
        0 <= j < ls.len(),
        plain_acts(xs),
    ensures
        all_plain(ls.update(j, more(ls[j], xs))),
{
    reveal(all_plain);
    reveal(plain_acts);
    let ms = ls.update(j, more(ls[j], xs));
    let a = ls[j].acts;
    assert(plain_acts(a));
    assert forall|k: int| 0 <= k < ms.len() implies #[trigger] plain_acts(ms[k].acts) by {
        if k == j {
            assert forall|i: int| 0 <= i < (a + xs).len() implies !is_rec(#[trigger] (a + xs)[i]) by {
                if i < a.len() {
                    assert((a + xs)[i] == a[i]);
                } else {
                    assert((a + xs)[i] == xs[i - a.len()]);
                }
            }
        } else {
            assert(plain_acts(ls[k].acts));
        }
    }
}

proof fn lemma_push_plain(ls: Seq<Life>, l: Life)
    requires
        all_plain(ls),
        plain_acts(l.acts),
    ensures
        all_plain(ls.push(l)),
{
    reveal(all_plain);
    assert forall|k: int| 0 <= k < ls.push(l).len() implies #[trigger] plain_acts(ls.push(l)[k].acts) by {
        if k < ls.len() {
            assert(plain_acts(ls[k].acts));
        }
    }
}

proof fn lemma_tick_plain(old: SpecServer, w: World)
    requires
        all_plain(w.ls),
    ensures
        all_plain(tick_next(old, w).ls),
{
    let ms = tick_next(old, w).ls;
    let xs = seq![Act::Tick { at: old.hist.len() as int }];
    assert(plain_acts(xs)) by {
        reveal(plain_acts);
    }
    assert forall|k: int| 0 <= k < ms.len() implies #[trigger] plain_acts(ms[k].acts) by {
        lemma_more_plain(w.ls, k, xs);
        reveal(all_plain);
        assert(plain_acts(w.ls[k].acts));
        let ns = w.ls.update(k, more(w.ls[k], xs));
        assert(plain_acts(ns[k].acts));
    }
    reveal(all_plain);
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_plain(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        all_plain(w.ls),
    ensures
        all_plain(moved_next(old, u, new, w).ls),
{
    reveal(moved_next);
    let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
    assert forall|c: ConnId| old.slots.contains_key(c) implies w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    match u {
        Unit::Observe { e } => if e is Clock {
            lemma_tick_plain(old, w);
        },
        Unit::Datagram { d, from, now, rnd } => match shell_route(old, d, from) {
            SpecRoute::Existing(c) => if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
                lemma_heard_plain(old, new, w, c, n, r);
            },
            SpecRoute::NewInitial => if new.slots != old.slots {
                let q = new.slots[new_slot(old, new)].q;
                lemma_log_plain(q.log, 1, q.log.len() as int, n, r, 0);
                lemma_push_plain(w.ls, life_of(q, d, n, r));
            },
            _ => {},
        },
        Unit::Pump { .. } => {
            let c = pumped(old, u, new).0;
            lemma_pumped(old, u, new);
            lemma_heard_plain(old, new, w, c, stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), r);
        },
        Unit::Transmit { slot, now } => {
            let xs = sent_acts(n, old.slots[slot].q, new.slots[slot].q, new.hist.len() - n, crate::sealed::unit_gens(old, slot, now, new));
            assert(plain_acts(xs)) by {
                reveal(plain_acts);
            }
            lemma_more_plain(w.ls, w.who[slot], xs);
        },
        Unit::Slot { c } => if !new.slots.contains_key(c) {
            let xs = seq![Act::Gone { at: n }];
            assert(plain_acts(xs)) by {
                reveal(plain_acts);
            }
            lemma_more_plain(w.ls, w.who[c], xs);
        },
        _ => {},
    }
}

/// What HTTP/3 read and answered is none of recovery's.
proof fn lemma_said_plain(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        all_plain(moved_next(old, u, new, w).ls),
    ensures
        all_plain(acts_next(old, u, new, w).ls),
{
    let (a, b) = (moved_next(old, u, new, w).ls, acts_next(old, u, new, w).ls);
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(all_plain);
    reveal(plain_acts);
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] plain_acts(b[j].acts) by {
        assert(plain_acts(a[j].acts) && crate::h3_told::said_on(a[j], b[j]));
        assert forall|i: int| 0 <= i < b[j].acts.len() implies !is_rec(#[trigger] b[j].acts[i]) by {
            if i < a[j].acts.len() {
                assert(b[j].acts[i] == a[j].acts[i]);
            } else {
                assert(crate::h3_told::is_said(b[j].acts[i]));
            }
        }
    }
}

proof fn lemma_heard_plain(old: SpecServer, new: SpecServer, w: World, c: ConnId, at: int, r: int)
    requires
        world_ok(old, w),
        w.who.contains_key(c),
        all_plain(w.ls),
    ensures
        all_plain(heard_next(old, new, w, c, at, r).ls),
{
    let (l, x, y) = (w.ls[w.who[c]], old.slots[c].q.log, new.slots[c].q.log);
    lemma_log_plain(y, x.len() as int, y.len() as int, at, r, l.acts.len());
    lemma_more_plain(w.ls, w.who[c], heard_more(l, x, y, at, r));
}

/// The lives of a run at view `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_plain_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_plain(led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(all_plain);
    } else {
        lemma_plain_upto(h, cfg, run, units, k - 1);
        lemma_led_step(h, cfg, run, units, k - 1);
        let (old, u, new, r) = (run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1));
        lemma_unit_plain(old, u, new, r.0);
        lemma_said_plain(old, u, new, r.0);
        lemma_filled_plain(old, u, new, place_of(run, units, k - 1), r);
    }
}

/// The ghosts beside the acts are no acts.
proof fn lemma_filled_plain(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led)
    requires
        all_plain(acts_next(old, u, new, r.0).ls),
    ensures
        all_plain(led_next(old, u, new, at, r).0.ls),
{
    reveal(led_next);
    reveal(all_plain);
    let (a, b) = (acts_next(old, u, new, r.0).ls, led_next(old, u, new, at, r).0.ls);
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] plain_acts(b[j].acts) by {
        assert(plain_acts(a[j].acts));
        assert(b[j].acts == a[j].acts);
    }
}

/// Those of one life.
#[verifier::spinoff_prover]
proof fn lemma_whole_tabled_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        forall|i: int| 0 <= i < whole(run, units, ls)[j].acts.len() ==> #[trigger] crate::tabled::internal_known(
            h, cfg, whole(run, units, ls)[j], whole(run, units, ls)[j].acts, i),
{
    hide(run_ok);
    crate::tabled::lemma_tabled(h, cfg, run, units, ls, j);
}

/// Each close of INTERNAL_ERROR of the whole lives is known (`tabled`).
#[verifier::spinoff_prover]
proof fn lemma_whole_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        one_clock(h),
    ensures
        ({
            let ms = whole(run, units, ls);
            forall|j: int, i: int| 0 <= j < ms.len() && 0 <= i < ms[j].acts.len() ==> #[trigger] crate::tabled::internal_known(h, cfg, ms[j], ms[j].acts, i)
        }),
{
    hide(server_ok_run);
    let ms = whole(run, units, ls);
    assert(ms.len() == ls.len()) by {
        crate::woven::lemma_wholes_upto(h, cfg, run, units, units.len() as int, units.len() as int);
        reveal(lives_are);
        reveal(wholes);
    }
    assert forall|j: int, i: int| 0 <= j < ms.len() && 0 <= i < ms[j].acts.len() implies #[trigger] crate::tabled::internal_known(h, cfg, ms[j], ms[j].acts, i) by {
        lemma_whole_tabled_at(h, cfg, run, units, ls, j);
    }
}

/// How the life ended holds of one whole life (`gone_told`).
#[verifier::spinoff_prover]
proof fn lemma_whole_gone_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        one_clock(h),
        0 <= j < ls.len(),
        same_life(ls[j], whole(run, units, ls)[j]),
        accounts_beside(h, cfg, ls, whole(run, units, ls)),
    ensures
        crate::master::gone_known(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    assert(life_timed(h, ls[j]));
    crate::blind::lemma_blind_timed(h, ls[j], whole(run, units, ls)[j]);
    crate::gone_told::lemma_lift_gone_whole(h, cfg, run, units, ls, j);
}

/// How each life that ended went holds of the whole lives.
#[verifier::spinoff_prover]
proof fn lemma_whole_gone(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        one_clock(h),
        same_lives(ls, whole(run, units, ls)),
        accounts_beside(h, cfg, ls, whole(run, units, ls)),
    ensures
        crate::blind_rest::all_gone(h, cfg, whole(run, units, ls)),
{
    hide(server_ok_run);
    hide(accounts_beside);
    reveal(crate::blind_rest::all_gone);
    let ms = whole(run, units, ls);
    assert(ls.len() == ms.len() && forall|j: int| 0 <= j < ls.len() ==> same_life(#[trigger] ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert forall|j: int| 0 <= j < ms.len() implies crate::master::gone_known(h, cfg, #[trigger] ms[j]) by {
        assert(same_life(ls[j], ms[j]));
        lemma_whole_gone_at(h, cfg, run, units, ls, j);
    }
}

/// What the run says of each datagram received, a token's end of it read by the whole lives.
#[verifier::spinoff_prover]
proof fn lemma_whole_recv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        one_clock(h),
        same_lives(ls, whole(run, units, ls)),
        accounts_beside(h, cfg, ls, whole(run, units, ls)),
    ensures
        crate::blind_recv::all_recv_moved(h, cfg, ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    let ms = whole(run, units, ls);
    assert forall|j: int| 0 <= j < ls.len() implies life_timed(h, #[trigger] ls[j]) by {}
    assert(ls.len() == ms.len() && forall|j: int| 0 <= j < ls.len() ==> same_life(#[trigger] ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert forall|j: int| 0 <= j < ms.len() implies life_timed(h, #[trigger] ms[j]) by {
        assert(same_life(ls[j], ms[j]));
        crate::blind::lemma_blind_timed(h, ls[j], ms[j]);
    }
    assert(crate::gone_told::run_told(h, cfg, run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    reveal(crate::blind_recv::all_recv_moved);
    assert(crate::blind_recv::both_timed(h, ls, ms)) by {
        reveal(crate::blind_recv::both_timed);
    }
    assert forall|at: int| 0 <= at < h.len() && (#[trigger] h[at]) is Recv implies crate::blind_recv::recv_moved(h, cfg, ls, ms, at) by {
        crate::lifted::lemma_started(h, cfg, run, units);
        crate::answers::lemma_answered_moved(h, cfg, run, units, ls, ms, at);
        crate::begun::lemma_begun_moved(h, cfg, run, units, ls, ms, at);
    }
}

/// `lemma_blind_proved`, in a context of its own.
proof fn lemma_blind_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        accounts_beside(h, cfg, ls, ms),
        crate::blind_rest::all_gone(h, cfg, ms),
        crate::blind_recv::all_recv_moved(h, cfg, ls, ms),
        forall|j: int, i: int| 0 <= j < ms.len() && 0 <= i < ms[j].acts.len() ==> #[trigger] crate::tabled::internal_known(h, cfg, ms[j], ms[j].acts, i),
    ensures
        accounts_proved(h, cfg, ms),
{
    hide(accounts_proved);
    crate::blind_rest::lemma_blind_proved(h, cfg, ls, ms);
}

/// What the whole lives of a run have of the lives without loss recovery's acts, and beside them.
#[verifier::spinoff_prover]
proof fn lemma_whole_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        accounts_beside(h, cfg, ls, whole(run, units, ls)),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        one_clock(h),
    ensures
        same_lives(ls, whole(run, units, ls)),
        ({
            let ms = whole(run, units, ls);
            &&& crate::blind_rest::all_gone(h, cfg, ms)
            &&& crate::blind_recv::all_recv_moved(h, cfg, ls, ms)
            &&& forall|j: int, i: int| 0 <= j < ms.len() && 0 <= i < ms[j].acts.len() ==> #[trigger] crate::tabled::internal_known(h, cfg, ms[j], ms[j].acts, i)
        }),
{
    hide(server_ok_run);
    hide(accounts_beside);
    lemma_plain_upto(h, cfg, run, units, units.len() as int);
    assert(all_plain(ls)) by {
        reveal(lives_are);
    }
    assert forall|j: int| 0 <= j < ls.len() implies #[trigger] plain_acts(ls[j].acts) by {
        reveal(all_plain);
    }
    lemma_whole_same(h, cfg, run, units, ls);
    lemma_whole_tabled(h, cfg, run, units, ls);
    lemma_whole_gone(h, cfg, run, units, ls);
    lemma_whole_recv(h, cfg, run, units, ls);
}

/// The whole lives of a run keep the conjuncts of the master theorem that `accounts_proved` has.
pub proof fn lemma_whole_proved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        accounts_beside(h, cfg, ls, whole(run, units, ls)),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        one_clock(h),
    ensures
        same_lives(ls, whole(run, units, ls)),
        accounts_proved(h, cfg, whole(run, units, ls)),
{
    hide(server_ok_run);
    hide(accounts_proved);
    lemma_whole_facts(h, cfg, run, units, ls);
    lemma_blind_of(h, cfg, ls, whole(run, units, ls));
}

/// The whole lives of a longer run go on from those of a shorter.
pub proof fn lemma_whole_grows(h: Seq<Ev>, cfg: SpecConfig, run0: Seq<SpecServer>, units0: Seq<Unit>, ls0: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>,
    ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run0.is_prefix_of(run) && units0.is_prefix_of(units),
        run0.len() == units0.len() + 1,
        ls0 == led_of(run0, units0, units0.len() as int).0.ls,
        ls == led_of(run, units, units.len() as int).0.ls,
        grows(ls0, ls),
    ensures
        grows(whole(run0, units0, ls0), whole(run, units, ls)),
{
    hide(server_ok_run);
    let (m, n) = (units0.len() as int, units.len() as int);
    lemma_whole_prefix(run0, units0, run, units, m);
    lemma_led_prefix(run0, units0, run, units, m);
    lemma_wholes_upto(h, cfg, run, units, m, n);
    lemma_wholes_upto(h, cfg, run, units, m, m);
    reveal(wholes);
    let (a, b) = (whole(run0, units0, ls0), whole(run, units, ls));
    let (fs, gs) = (whole_of(run, units, m), whole_of(run, units, n));
    assert forall|j: int| 0 <= j < a.len() implies life_grows(#[trigger] a[j], b[j]) by {
        assert(life_grows(ls0[j], ls[j]));
        assert(fs[j].is_prefix_of(gs[j]));
    }
}

} // verus!
