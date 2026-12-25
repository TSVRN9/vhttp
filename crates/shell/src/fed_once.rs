//! No two calls of TLS in two connections were given the same random draw (`master::rand_apart`, RFC 9001 §4, T2): only a turn's one
//! unit of work calls TLS, it serves one connection, and each part of a draw is one unit's (`draws_once`). By induction over the run:
//! every call so far was given a draw whose work part lies below the rank the units have drawn to (docs/areas/cl-lift.md).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::came::{lemma_turn_at, turn_at};
use crate::draws::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::pump_step;
use quictls::glue::TlsCall;

verus! {

/// Every call of TLS among the acts `a` was given a draw whose work part has a rank in `lo..hi`.
pub open spec fn fed_within(a: Seq<Act>, lo: int, hi: int) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Tls { rand, .. } ==> lo <= rank((rand, 1)) < hi)
}

/// So for each of the lives, and no two of them share a draw.
#[verifier::opaque]
pub open spec fn fed_apart(ls: Seq<Life>, hi: int) -> bool {
    &&& forall|j: int| 0 <= j < ls.len() ==> fed_within((#[trigger] ls[j]).acts, 0, hi)
    &&& forall|j: int, k: int| 0 <= j < ls.len() && 0 <= k < ls.len() && j != k ==> tls_apart(#[trigger] ls[j], #[trigger] ls[k])
}

/// The acts of a log all have the draw `r`.
proof fn lemma_log_draw(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= k <= log.len(),
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> ((#[trigger] log_acts(log, n, k, at, r, m)[i]) matches Act::Tls { rand, .. }
            ==> rand == r),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_draw(log, n, k - 1, at, r, m);
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        assert forall|i: int| 0 <= i < ys.len() implies ((#[trigger] ys[i]) matches Act::Tls { rand, .. } ==> rand == r) by {
            if i < xs.len() {
                assert(ys[i] == xs[i]);
            }
        }
    }
}

/// `b` is `a` with one life more or longer, by acts whose calls of TLS all have the draw `r`; or by none that calls TLS.
pub open spec fn one_fed(a: Seq<Life>, b: Seq<Life>, r: int) -> bool {
    exists|c: int| #![trigger b[c]] a.len() <= b.len() <= a.len() + 1 && 0 <= c && (a.len() < b.len() ==> c == a.len()) && fed_more(a, b, c, r)
}

pub open spec fn fed_more(a: Seq<Life>, b: Seq<Life>, c: int, r: int) -> bool {
    &&& forall|j: int| 0 <= j < b.len() && j != c ==> j < a.len() && (#[trigger] b[j]).acts == a[j].acts
    &&& c < b.len() ==> forall|i: int| 0 <= i < b[c].acts.len() ==> ((#[trigger] b[c].acts[i]) matches Act::Tls { rand, .. } ==> rand == r || c
        < a.len() && a[c].acts.contains(b[c].acts[i]))
}

/// The lives differ from those before only by acts that do not call TLS.
pub open spec fn none_fed(a: Seq<Life>, b: Seq<Life>) -> bool {
    &&& a.len() == b.len()
    &&& forall|j: int, i: int| #![trigger b[j].acts[i]]
        0 <= j < b.len() && 0 <= i < b[j].acts.len() ==> !(b[j].acts[i] is Tls) || a[j].acts.contains(b[j].acts[i])
}

proof fn lemma_more_acts(l: Life, xs: Seq<Act>, i: int)
    requires
        0 <= i < more(l, xs).acts.len(),
    ensures
        l.acts.contains(more(l, xs).acts[i]) || xs.contains(more(l, xs).acts[i]),
{
    let n = l.acts.len() as int;
    if i < n {
        assert(more(l, xs).acts[i] == l.acts[i]);
    } else {
        assert(more(l, xs).acts[i] == xs[i - n]);
    }
}

/// A step that gives slot `c`'s life what its connection logged.
proof fn lemma_heard_fed(old: SpecServer, new: SpecServer, w: World, c: ConnId, at: int, r: int)
    requires
        world_ok(old, w),
        w.who.contains_key(c),
    ensures
        one_fed(w.ls, heard_next(old, new, w, c, at, r).ls, r),
{
    let j = w.who[c];
    let (a, b) = (w.ls, heard_next(old, new, w, c, at, r).ls);
    let (x, y) = (old.slots[c].q.log, new.slots[c].q.log);
    let xs = heard_more(a[j], x, y, at, r);
    lemma_log_draw(y, x.len() as int, y.len() as int, at, r, a[j].acts.len());
    assert(0 <= j < a.len());
    assert(b[j] == more(a[j], xs));
    assert forall|i: int| 0 <= i < b[j].acts.len() implies ((#[trigger] b[j].acts[i]) matches Act::Tls { rand, .. } ==> rand == r || a[j].acts.contains(
        b[j].acts[i],
    )) by {
        lemma_more_acts(a[j], xs, i);
    }
    assert(fed_more(a, b, j, r));
}

/// A step that begins a life.
proof fn lemma_born_fed(old: SpecServer, new: SpecServer, w: World, c: ConnId, d: Seq<u8>, r: int)
    ensures
        one_fed(w.ls, born_next(old, w, c, life_of(new.slots[c].q, d, old.hist.len() as int, r)).ls, r),
{
    let q = new.slots[c].q;
    let b = born_next(old, w, c, life_of(q, d, old.hist.len() as int, r)).ls;
    lemma_log_draw(q.log, 1, q.log.len() as int, old.hist.len() as int, r, 0);
    assert(b[w.ls.len() as int].acts == log_acts(q.log, 1, q.log.len() as int, old.hist.len() as int, r, 0));
    assert(fed_more(w.ls, b, w.ls.len() as int, r));
}

/// Acts that call no TLS, for one life.
proof fn lemma_quiet_fed(ls: Seq<Life>, j: int, xs: Seq<Act>)
    requires
        0 <= j < ls.len(),
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Tls),
    ensures
        none_fed(ls, ls.update(j, more(ls[j], xs))),
{
    let b = ls.update(j, more(ls[j], xs));
    assert forall|k: int, i: int| #![trigger b[k].acts[i]] 0 <= k < b.len() && 0 <= i < b[k].acts.len() implies !(b[k].acts[i] is Tls)
        || ls[k].acts.contains(b[k].acts[i]) by {
        if k == j {
            lemma_more_acts(ls[j], xs, i);
        }
    }
}

proof fn lemma_tick_fed(old: SpecServer, w: World)
    ensures
        none_fed(w.ls, tick_next(old, w).ls),
{
    let b = tick_next(old, w).ls;
    let xs = seq![Act::Tick { at: old.hist.len() as int }];
    assert forall|k: int, i: int| #![trigger b[k].acts[i]] 0 <= k < b.len() && 0 <= i < b[k].acts.len() implies !(b[k].acts[i] is Tls)
        || w.ls[k].acts.contains(b[k].acts[i]) by {
        if !over(w.ls[k]) {
            lemma_more_acts(w.ls[k], xs, i);
        }
    }
}

/// The slot that a backlog step served is one that the step can have served.
pub proof fn lemma_pumped(old: SpecServer, u: Unit, new: SpecServer)
    requires
        u is Pump,
        unit_ok(old, u, new),
    ensures
        old.slots.contains_key(pumped(old, u, new).0),
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (c0, ev0, prog0) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.hist == old.hist;
    let x0 = (c0, ev0, prog0);
    assert(pump_step(old.slots[x0.0].q, now, rnd, new.slots[x0.0].q, x0.1, x0.2));
}

/// What one unit adds: calls of TLS only if it is a turn's work, then of one life and with the turn's draw.
#[verifier::spinoff_prover]
proof fn lemma_unit_fed(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
    ensures
        u is Datagram || u is Pump ==> one_fed(w.ls, moved_next(old, u, new, w).ls, draw_ix(old.hist)) || none_fed(w.ls, moved_next(old, u, new, w).ls),
        !(u is Datagram || u is Pump) ==> none_fed(w.ls, moved_next(old, u, new, w).ls),
{
    reveal(moved_next);
    let r = draw_ix(old.hist);
    assert forall|c: ConnId| old.slots.contains_key(c) implies w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    match u {
        Unit::Observe { e } => if e is Clock {
            lemma_tick_fed(old, w);
        },
        Unit::Datagram { d, from, now, rnd } => match route_spec(old.route, d) {
            SpecRoute::Existing(c) => if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
                lemma_heard_fed(old, new, w, c, old.hist.len() as int, r);
            },
            SpecRoute::NewInitial => if new.slots != old.slots {
                lemma_born_fed(old, new, w, new_slot(old, new), d, r);
            },
            _ => {},
        },
        Unit::Pump { .. } => {
            let c = pumped(old, u, new).0;
            lemma_pumped(old, u, new);
            lemma_heard_fed(old, new, w, c, stash_ix(old.hist, w.owner, w.who[c], old.slots[c].q), r);
        },
        Unit::Transmit { slot, now } => {
            let gs = crate::sealed::unit_gens(old, slot, now, new);
            lemma_quiet_fed(w.ls, w.who[slot], sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, new.hist.len() - old.hist.len(), gs));
        },
        Unit::Slot { c } => if !new.slots.contains_key(c) {
            lemma_quiet_fed(w.ls, w.who[c], seq![Act::Gone { at: old.hist.len() as int }]);
        },
        _ => {},
    }
}

/// One unit on, when it called TLS with the draw `r`.
#[verifier::spinoff_prover]
proof fn lemma_fed_on(a: Seq<Life>, b: Seq<Life>, r: int, hi: int)
    requires
        fed_apart(a, hi),
        one_fed(a, b, r),
        r >= 0 && hi <= rank((r, 1)),
    ensures
        fed_apart(b, rank((r, 1)) + 1),
{
    reveal(fed_apart);
    let c = choose|c: int| #![trigger b[c]] a.len() <= b.len() <= a.len() + 1 && 0 <= c && (a.len() < b.len() ==> c == a.len()) && fed_more(a, b, c, r);
    let top = rank((r, 1)) + 1;
    assert forall|j: int, i: int| #![trigger b[j].acts[i]] 0 <= j < b.len() && 0 <= i < b[j].acts.len() && b[j].acts[i] is Tls implies 0 <= rank(
        (b[j].acts[i]->Tls_rand, 1),
    ) < top && (j != c ==> b[j].acts[i]->Tls_rand != r && a[j].acts[i] == b[j].acts[i]) && (b[j].acts[i]->Tls_rand == r || j < a.len()
        && a[j].acts.contains(b[j].acts[i])) by {
        if j != c {
            assert(b[j].acts == a[j].acts);
            assert(fed_within(a[j].acts, 0, hi));
            assert(a[j].acts[i] is Tls);
        } else if b[j].acts[i]->Tls_rand != r {
            let m = choose|m: int| 0 <= m < a[c].acts.len() && a[c].acts[m] == b[c].acts[i];
            assert(fed_within(a[c].acts, 0, hi));
            assert(a[c].acts[m] is Tls);
        }
    }
    assert forall|j: int| 0 <= j < b.len() implies fed_within((#[trigger] b[j]).acts, 0, top) by {}
    assert forall|j: int, k: int| 0 <= j < b.len() && 0 <= k < b.len() && j != k implies tls_apart(#[trigger] b[j], #[trigger] b[k]) by {
        assert forall|i: int, m: int| #![trigger b[j].acts[i], b[k].acts[m]]
            0 <= i < b[j].acts.len() && 0 <= m < b[k].acts.len() && b[j].acts[i] is Tls && b[k].acts[m] is Tls implies b[j].acts[i]->Tls_rand
            != b[k].acts[m]->Tls_rand by {
            let (x, y) = (b[j].acts[i], b[k].acts[m]);
            if x->Tls_rand != r && y->Tls_rand != r {
                let p = choose|p: int| 0 <= p < a[j].acts.len() && a[j].acts[p] == x;
                let q = choose|q: int| 0 <= q < a[k].acts.len() && a[k].acts[q] == y;
                assert(tls_apart(a[j], a[k]));
                assert(a[j].acts[p] is Tls && a[k].acts[q] is Tls);
            }
        }
    }
}

/// One unit on, when it called none.
#[verifier::spinoff_prover]
proof fn lemma_unfed_on(a: Seq<Life>, b: Seq<Life>, hi: int, top: int)
    requires
        fed_apart(a, hi),
        none_fed(a, b),
        hi <= top,
    ensures
        fed_apart(b, top),
{
    reveal(fed_apart);
    assert forall|j: int| 0 <= j < b.len() implies fed_within((#[trigger] b[j]).acts, 0, top) by {
        assert forall|i: int| 0 <= i < b[j].acts.len() && (#[trigger] b[j].acts[i]) is Tls implies 0 <= rank((b[j].acts[i]->Tls_rand, 1)) < top by {
            let m = choose|m: int| 0 <= m < a[j].acts.len() && a[j].acts[m] == b[j].acts[i];
            assert(fed_within(a[j].acts, 0, hi));
            assert(a[j].acts[m] is Tls);
        }
    }
    assert forall|j: int, k: int| 0 <= j < b.len() && 0 <= k < b.len() && j != k implies tls_apart(#[trigger] b[j], #[trigger] b[k]) by {
        assert forall|i: int, m: int| #![trigger b[j].acts[i], b[k].acts[m]]
            0 <= i < b[j].acts.len() && 0 <= m < b[k].acts.len() && b[j].acts[i] is Tls && b[k].acts[m] is Tls implies b[j].acts[i]->Tls_rand
            != b[k].acts[m]->Tls_rand by {
            let p = choose|p: int| 0 <= p < a[j].acts.len() && a[j].acts[p] == b[j].acts[i];
            let q = choose|q: int| 0 <= q < a[k].acts.len() && a[k].acts[q] == b[k].acts[m];
            assert(tls_apart(a[j], a[k]));
            assert(a[j].acts[p] is Tls && a[k].acts[q] is Tls);
        }
    }
}

/// What HTTP/3 read and answered called no TLS.
proof fn lemma_said_fed(old: SpecServer, u: Unit, new: SpecServer, w: World)
    ensures
        none_fed(moved_next(old, u, new, w).ls, acts_next(old, u, new, w).ls),
{
    crate::h3_told::lemma_moved(old, u, new, w);
    let (a, b) = (moved_next(old, u, new, w).ls, acts_next(old, u, new, w).ls);
    assert forall|j: int, i: int| #![trigger b[j].acts[i]] 0 <= j < b.len() && 0 <= i < b[j].acts.len() implies !(b[j].acts[i] is Tls)
        || a[j].acts.contains(b[j].acts[i]) by {
        assert(crate::h3_told::said_on(a[j], b[j]));
        if i < a[j].acts.len() {
            assert(b[j].acts[i] == a[j].acts[i]);
        } else {
            assert(crate::h3_told::is_said(b[j].acts[i]));
        }
    }
}

/// The ghosts beside the acts are no acts.
proof fn lemma_same_acts(a: Seq<Life>, b: Seq<Life>, hi: int)
    requires
        fed_apart(a, hi),
        a.len() == b.len(),
        forall|j: int| 0 <= j < b.len() ==> (#[trigger] b[j]).acts == a[j].acts,
    ensures
        fed_apart(b, hi),
{
    assert forall|j: int, i: int| #![trigger b[j].acts[i]] 0 <= j < b.len() && 0 <= i < b[j].acts.len() implies a[j].acts.contains(b[j].acts[i]) by {
        assert(a[j].acts[i] == b[j].acts[i]);
    }
    lemma_unfed_on(a, b, hi, hi);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_fed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        fed_apart(led_of(run, units, k).0.ls, drawn_to(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(fed_apart);
    } else {
        let i = k - 1;
        lemma_fed_upto(h, cfg, run, units, i);
        lemma_led_step(h, cfg, run, units, i);
        lemma_place_of(run, units, i);
        let (old, u, new, r) = (run[i], units[i], run[k], led_of(run, units, i));
        let (hi, top) = (drawn_to(run, units, i), drawn_to(run, units, k));
        let (m, w2) = (moved_next(old, u, new, r.0), acts_next(old, u, new, r.0));
        lemma_unit_fed(old, u, new, r.0);
        if (u is Datagram || u is Pump) && one_fed(r.0.ls, m.ls, draw_ix(old.hist)) {
            let p = place_of(run, units, i);
            crate::taken::lemma_prefix(h, cfg, run, units, i);
            lemma_turn_at(old.hist, u, p);
            lemma_draw_ix(old.hist, p.0);
            lemma_fed_on(r.0.ls, m.ls, p.0, hi);
        } else {
            lemma_unfed_on(r.0.ls, m.ls, hi, top);
        }
        lemma_said_fed(old, u, new, r.0);
        lemma_unfed_on(m.ls, w2.ls, top, top);
        reveal(led_next);
        lemma_same_acts(w2.ls, led_of(run, units, k).0.ls, top);
    }
}

// ---- a draw that a Stateless Reset took (`master::resets_apart`) ---------------------------------------------------------

/// No call of TLS was given the draw `q`.
pub open spec fn unfed(ls: Seq<Life>, q: int) -> bool {
    forall|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> (ls[j].acts[i] matches Act::Tls { rand, .. }
        ==> rand != q)
}

proof fn lemma_unfed_step(a: Seq<Life>, b: Seq<Life>, r: int, q: int)
    requires
        unfed(a, q),
        one_fed(a, b, r) && r != q || none_fed(a, b),
    ensures
        unfed(b, q),
{
    assert forall|j: int, i: int| #![trigger b[j].acts[i]] 0 <= j < b.len() && 0 <= i < b[j].acts.len() && b[j].acts[i] is Tls implies b[j].acts[i]->Tls_rand
        != q by {
        let x = b[j].acts[i];
        if j < a.len() && a[j].acts.contains(x) {
            let m = choose|m: int| 0 <= m < a[j].acts.len() && a[j].acts[m] == x;
            assert(a[j].acts[m] is Tls);
        } else if one_fed(a, b, r) && r != q {
            let c = choose|c: int| #![trigger b[c]] a.len() <= b.len() <= a.len() + 1 && 0 <= c && (a.len() < b.len() ==> c == a.len()) && fed_more(
                a, b, c, r);
            if j != c {
                assert(b[j].acts == a[j].acts);
                assert(a[j].acts[i] == x);
            }
        }
    }
}

/// A datagram answered without a connection is no life's.
#[verifier::spinoff_prover]
proof fn lemma_answer_unfed(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        u is Datagram,
        unit_ok(old, u, new),
        new.hist.len() == old.hist.len() + 2,
    ensures
        moved_next(old, u, new, w).ls == w.ls,
{
    reveal(moved_next);
}

/// The calls of TLS before a unit had draws of a lower rank.
proof fn lemma_unfed_below(ls: Seq<Life>, hi: int, q: int)
    requires
        fed_apart(ls, hi),
        hi <= rank((q, 1)),
    ensures
        unfed(ls, q),
{
    reveal(fed_apart);
    assert forall|j: int, m: int| #![trigger ls[j].acts[m]] 0 <= j < ls.len() && 0 <= m < ls[j].acts.len() && ls[j].acts[m] is Tls implies ls[j].acts[m]->Tls_rand
        != q by {
        assert(fed_within(ls[j].acts, 0, hi));
    }
}

proof fn lemma_unfed_same(a: Seq<Life>, b: Seq<Life>, q: int)
    requires
        unfed(a, q),
        a.len() == b.len(),
        forall|j: int| 0 <= j < b.len() ==> (#[trigger] b[j]).acts == a[j].acts,
    ensures
        unfed(b, q),
{
    assert forall|j: int, m: int| #![trigger b[j].acts[m]] 0 <= j < b.len() && 0 <= m < b[j].acts.len() && b[j].acts[m] is Tls implies b[j].acts[m]->Tls_rand
        != q by {
        assert(a[j].acts[m] is Tls);
    }
}

/// Where unit `i` of the run drew, and what it leaves the lives.
#[verifier::spinoff_prover]
proof fn lemma_unit_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        world_ok(run[i], led_of(run, units, i).0),
        unit_ok(run[i], units[i], run[i + 1]),
        units[i] is Datagram || units[i] is Pump ==> turn_at(run[i].hist, draw_ix(run[i].hist)) && drawn_to(run, units, i) <= rank(
            (draw_ix(run[i].hist), 1),
        ) < drawn_to(run, units, i + 1),
        drawn_to(run, units, i) <= drawn_to(run, units, i + 1),
        ({
            let (a, b) = (acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0).ls, led_of(run, units, i + 1).0.ls);
            a.len() == b.len() && forall|j: int| 0 <= j < b.len() ==> (#[trigger] b[j]).acts == a[j].acts
        }),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, i);
    lemma_place_of(run, units, i);
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    let (old, u) = (run[i], units[i]);
    if u is Datagram || u is Pump {
        let p = place_of(run, units, i);
        lemma_turn_at(old.hist, u, p);
        lemma_draw_ix(old.hist, p.0);
    }
    reveal(led_next);
}

#[verifier::spinoff_prover]
proof fn lemma_unfed_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, q: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k + 1].hist.len() == run[k].hist.len() + 2,
        turn_at(run[k].hist, q),
    ensures
        unfed(led_of(run, units, k + 1).0.ls, q),
        drawn_to(run, units, k + 1) > rank((q, 1)),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_unit_at(h, cfg, run, units, k);
    lemma_draw_ix(run[k].hist, q);
    lemma_fed_upto(h, cfg, run, units, k);
    lemma_unfed_below(w.ls, drawn_to(run, units, k), q);
    lemma_answer_unfed(run[k], units[k], run[k + 1], w);
    let b = acts_next(run[k], units[k], run[k + 1], w).ls;
    lemma_said_fed(run[k], units[k], run[k + 1], w);
    lemma_unfed_step(w.ls, b, draw_ix(run[k].hist), q);
    lemma_unfed_same(b, led_of(run, units, k + 1).0.ls, q);
}

#[verifier::spinoff_prover]
proof fn lemma_unfed_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, q: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        unfed(led_of(run, units, i).0.ls, q),
        drawn_to(run, units, i) > rank((q, 1)),
    ensures
        unfed(led_of(run, units, i + 1).0.ls, q),
        drawn_to(run, units, i + 1) > rank((q, 1)),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    let b = acts_next(run[i], units[i], run[i + 1], w).ls;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_unit_fed(run[i], units[i], run[i + 1], w);
    let m = moved_next(run[i], units[i], run[i + 1], w).ls;
    lemma_unfed_step(w.ls, m, draw_ix(run[i].hist), q);
    lemma_said_fed(run[i], units[i], run[i + 1], w);
    lemma_unfed_step(m, b, draw_ix(run[i].hist), q);
    lemma_unfed_same(b, led_of(run, units, i + 1).0.ls, q);
}

/// Unit `k` answered a datagram without a connection, in the turn that drew `q`: no call of TLS had the draw before, nor has it after.
#[verifier::spinoff_prover]
pub proof fn lemma_unfed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, q: int, k: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < n <= units.len(),
        units[k] is Datagram,
        run[k + 1].hist.len() == run[k].hist.len() + 2,
        turn_at(run[k].hist, q),
    ensures
        unfed(led_of(run, units, n).0.ls, q),
        drawn_to(run, units, n) > rank((q, 1)),
    decreases n,
{
    hide(server_ok_run);
    if n == k + 1 {
        lemma_unfed_first(h, cfg, run, units, q, k);
    } else {
        lemma_unfed_upto(h, cfg, run, units, q, k, n - 1);
        lemma_unfed_next(h, cfg, run, units, q, n - 1);
    }
}

} // verus!
