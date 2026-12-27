//! Between a turn's clock read and its datagram no connection heard anything: what a life hears of a datagram, or of one kept, takes the second
//! part of the turn's draw (`theorem::drew_at`), and no two units take one (`exact::drawn_to`). So the acts a life had when a datagram comes are
//! those before the clock read, the read, and acts that no fold over what was received sees (`heard::norm`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
#[cfg(verus_keep_ghost)]
use crate::draws::{draws, draws_once};
use crate::exact::*;
use crate::h3_told::{is_said, said_on};
use crate::heard::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::route::{ConnId, SpecRoute};
use quictls::glue::TlsCall;

verus! {

/// What life `l` heard after a clock read came with a draw below rank `hi`, of that read's turn or a later one.
pub open spec fn calm(l: Life, hi: int) -> bool {
    forall|e: int, i: int| 0 <= e < i < l.acts.len() ==> ((#[trigger] l.acts[e]) matches Act::Tick { at: t } ==> is_rx(#[trigger] l.acts[i])
        ==> rank((t + 1, 1)) < hi)
}

#[verifier::opaque]
pub open spec fn all_calm(ls: Seq<Life>, hi: int) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> calm(#[trigger] ls[j], hi)
}

/// `m` goes on from `l` and hears nothing.
pub open spec fn deaf_on(l: Life, m: Life) -> bool {
    &&& l.acts.len() <= m.acts.len()
    &&& forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] m.acts[i] == l.acts[i]
    &&& forall|i: int| l.acts.len() <= i < m.acts.len() ==> !is_rx(#[trigger] m.acts[i])
}

pub open spec fn all_deaf(a: Seq<Life>, b: Seq<Life>) -> bool {
    a.len() == b.len() && forall|j: int| 0 <= j < b.len() ==> deaf_on(a[j], #[trigger] b[j])
}

proof fn lemma_deaf_calm(a: Seq<Life>, b: Seq<Life>, hi: int, top: int)
    requires
        all_calm(a, hi),
        all_deaf(a, b),
        hi <= top,
    ensures
        all_calm(b, top),
{
    reveal(all_calm);
    assert forall|j: int| 0 <= j < b.len() implies calm(#[trigger] b[j], top) by {
        assert(deaf_on(a[j], b[j]) && calm(a[j], hi));
        assert forall|e: int, i: int| 0 <= e < i < b[j].acts.len() && (#[trigger] b[j].acts[e]) is Tick && is_rx(#[trigger] b[j].acts[i]) implies rank(
            (b[j].acts[e]->Tick_at + 1, 1),
        ) < top by {
            assert(b[j].acts[i] == a[j].acts[i]);
            assert(b[j].acts[e] == a[j].acts[e]);
        }
    }
}

proof fn lemma_more_deaf(l: Life, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !is_rx(#[trigger] xs[i]),
    ensures
        deaf_on(l, more(l, xs)),
{
    let m = more(l, xs);
    assert forall|i: int| l.acts.len() <= i < m.acts.len() implies !is_rx(#[trigger] m.acts[i]) by {
        assert(m.acts[i] == xs[i - l.acts.len()]);
    }
}

/// A unit that takes no part of the draw for work makes no life hear anything.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_deaf(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        !(u is Datagram || u is Pump),
    ensures
        all_deaf(w.ls, moved_next(old, u, new, w).ls),
{
    reveal(moved_next);
    let b = moved_next(old, u, new, w).ls;
    match u {
        Unit::Observe { e } => if e is Clock {
            let xs = seq![Act::Tick { at: old.hist.len() as int }];
            assert forall|j: int| 0 <= j < b.len() implies deaf_on(w.ls[j], #[trigger] b[j]) by {
                lemma_more_deaf(w.ls[j], xs);
            }
        },
        Unit::Transmit { slot, now } => {
            assert(old.slots.dom().contains(slot) && w.who.contains_key(slot));
            let gs = crate::sealed::unit_gens(old, slot, now, new);
            lemma_more_deaf(w.ls[w.who[slot]], sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, new.hist.len() - old.hist.len(), gs));
        },
        Unit::Slot { c } => if !new.slots.contains_key(c) {
            lemma_more_deaf(w.ls[w.who[c]], seq![Act::Gone { at: old.hist.len() as int }]);
        },
        _ => {},
    }
}

/// Nor do reads and answers, and the ghosts beside the acts.
#[verifier::spinoff_prover]
pub proof fn lemma_led_deaf(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led)
    ensures
        all_deaf(moved_next(old, u, new, r.0).ls, led_next(old, u, new, at, r).0.ls),
{
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(led_next);
    let (a, b, c) = (moved_next(old, u, new, r.0).ls, acts_next(old, u, new, r.0).ls, led_next(old, u, new, at, r).0.ls);
    assert forall|j: int| 0 <= j < c.len() implies deaf_on(a[j], #[trigger] c[j]) by {
        assert(said_on(a[j], b[j]));
        assert(c[j].acts == b[j].acts);
        assert forall|i: int| a[j].acts.len() <= i < c[j].acts.len() implies !is_rx(#[trigger] c[j].acts[i]) by {
            assert(is_said(b[j].acts[i]));
        }
    }
}

/// Lives whose clock reads are all before the draw `h[r]`.
proof fn lemma_ticks_calm(h: Seq<Ev>, ls: Seq<Life>, r: int, top: int)
    requires
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        forall|i: int| r <= i < h.len() ==> !(#[trigger] h[i] is Clock),
        rank((r, 1)) < top,
    ensures
        all_calm(ls, top),
{
    reveal(all_calm);
    assert forall|j: int| 0 <= j < ls.len() implies calm(#[trigger] ls[j], top) by {
        assert forall|e: int, i: int| 0 <= e < i < ls[j].acts.len() && (#[trigger] ls[j].acts[e]) is Tick && is_rx(#[trigger] ls[j].acts[i]) implies rank(
            (ls[j].acts[e]->Tick_at + 1, 1),
        ) < top by {
            assert(h[ls[j].acts[e]->Tick_at] is Clock);
        }
    }
}

/// The events that a work unit adds are no clock read.
proof fn lemma_work_adds(old: SpecServer, u: Unit, new: SpecServer, r: int)
    requires
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
        old.hist.is_prefix_of(new.hist),
        turn_at(old.hist, r),
    ensures
        forall|i: int| r <= i < new.hist.len() ==> !(#[trigger] new.hist[i] is Clock),
{
    crate::taken::lemma_unit_adds(old, u, new);
    assert forall|i: int| r <= i < new.hist.len() implies !(#[trigger] new.hist[i] is Clock) by {
        if i < old.hist.len() {
            assert(new.hist[i] == old.hist[i]);
        }
    }
}

/// Before the first unit nobody lives.
#[verifier::spinoff_prover]
proof fn lemma_calm_none(run: Seq<SpecServer>, units: Seq<Unit>, hi: int)
    ensures
        all_calm(led_of(run, units, 0).0.ls, hi),
{
    reveal(all_calm);
}

/// The lives of view `k` are calm.
#[verifier::opaque]
spec fn calm_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    all_calm(led_of(run, units, k).0.ls, drawn_to(run, units, k))
}

/// The run, for an induction that only hands it on.
#[verifier::opaque]
spec fn calm_runs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)
}

#[verifier::spinoff_prover]
proof fn lemma_calm_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        calm_runs(h, cfg, run, units),
        0 <= k < units.len(),
        calm_at(run, units, k),
    ensures
        calm_at(run, units, k + 1),
{
    hide(server_ok_run);
    reveal(calm_runs);
    reveal(calm_at);
    lemma_calm_next(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
proof fn lemma_calm_all(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        calm_runs(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        calm_at(run, units, k),
    decreases k,
{
    if k == 0 {
        reveal(calm_at);
        lemma_calm_none(run, units, drawn_to(run, units, 0));
    } else {
        lemma_calm_all(h, cfg, run, units, k - 1);
        lemma_calm_on(h, cfg, run, units, k - 1);
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_calm_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_calm(led_of(run, units, k).0.ls, drawn_to(run, units, k)),
{
    hide(server_ok_run);
    reveal(calm_runs);
    reveal(calm_at);
    lemma_calm_all(h, cfg, run, units, k);
}

/// Every view's history begins with the start.
#[verifier::spinoff_prover]
pub proof fn lemma_begun(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        run[k].hist.len() > 0,
        run[k].hist[0] is Start,
    decreases k,
{
    if k > 0 {
        lemma_begun(h, cfg, run, units, k - 1);
        assert(run[k - 1 + 1].hist.take(run[k - 1].hist.len() as int) == run[k - 1].hist);
        assert(run[k].hist[0] == run[k - 1].hist[0]);
    }
}

/// A unit that takes the draw of place `p`: every clock read is before it.
#[verifier::spinoff_prover]
proof fn lemma_calm_work(old: SpecServer, u: Unit, new: SpecServer, w2: World, p: (int, int), top: int)
    requires
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
        old.hist.is_prefix_of(new.hist),
        old.hist.len() > 0 && old.hist[0] is Start,
        drew_at(old.hist, u, p),
        world_ok(new, w2),
        top == rank(p) + 1,
    ensures
        all_calm(w2.ls, top),
{
    lemma_turn_at(old.hist, u, p);
    lemma_work_adds(old, u, new, p.0);
    lemma_ticks_calm(new.hist, w2.ls, p.0, top);
}

/// A unit that takes none: no life hears anything.
#[verifier::spinoff_prover]
proof fn lemma_calm_quiet(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, hi: int, top: int)
    requires
        unit_ok(old, u, new),
        !(u is Datagram || u is Pump),
        world_ok(old, r.0),
        all_calm(r.0.ls, hi),
        hi <= top,
    ensures
        all_calm(led_next(old, u, new, p, r).0.ls, top),
{
    lemma_unit_deaf(old, u, new, r.0);
    let m = moved_next(old, u, new, r.0).ls;
    lemma_deaf_calm(r.0.ls, m, hi, top);
    lemma_led_deaf(old, u, new, p, r);
    lemma_deaf_calm(m, led_next(old, u, new, p, r).0.ls, top, top);
}

/// What the run says of unit `k`, which goes from `old` with the lives `r`: `lemma_calm_step`'s premises.
#[verifier::opaque]
spec fn calm_ready(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, hi: int, top: int) -> bool {
    &&& unit_ok(old, u, new)
    &&& old.hist.is_prefix_of(new.hist)
    &&& old.hist.len() > 0 && old.hist[0] is Start
    &&& world_ok(old, r.0)
    &&& world_ok(new, led_next(old, u, new, p, r).0)
    &&& draws(u) ==> drew_at(old.hist, u, p) && hi <= rank(p) && top == rank(p) + 1
    &&& !draws(u) ==> top == hi
}

/// The draws of unit `k` and the start of its history.
#[verifier::spinoff_prover]
proof fn lemma_calm_drawn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        run[k].hist.len() > 0 && run[k].hist[0] is Start,
        draws(units[k]) ==> drew_from(run[k].hist, units[k], drawn_to(run, units, k), place_of(run, units, k)),
        draws(units[k]) ==> drawn_to(run, units, k + 1) == rank(place_of(run, units, k)) + 1,
        !draws(units[k]) ==> drawn_to(run, units, k + 1) == drawn_to(run, units, k),
{
    lemma_begun(h, cfg, run, units, k);
    lemma_place_of(run, units, k);
}

#[verifier::spinoff_prover]
proof fn lemma_calm_ready(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        calm_ready(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), drawn_to(run, units, k), drawn_to(run, units, k + 1)),
        led_of(run, units, k + 1) == led_next(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k)),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    lemma_calm_drawn(h, cfg, run, units, k);
    reveal(calm_ready);
}

#[verifier::spinoff_prover]
proof fn lemma_calm_step(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, hi: int, top: int)
    requires
        calm_ready(old, u, new, p, r, hi, top),
        all_calm(r.0.ls, hi),
    ensures
        all_calm(led_next(old, u, new, p, r).0.ls, top),
{
    reveal(calm_ready);
    if u is Datagram || u is Pump {
        lemma_calm_work(old, u, new, led_next(old, u, new, p, r).0, p, top);
    } else {
        lemma_calm_quiet(old, u, new, p, r, hi, top);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_calm_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        all_calm(led_of(run, units, k).0.ls, drawn_to(run, units, k)),
    ensures
        all_calm(led_of(run, units, k + 1).0.ls, drawn_to(run, units, k + 1)),
{
    hide(server_ok_run);
    lemma_calm_ready(h, cfg, run, units, k);
    lemma_calm_step(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k), drawn_to(run, units, k), drawn_to(run, units, k + 1));
}

/// No draw from rank `hi` on was heard by a life that read the clock of place `p`'s turn at act `e`.
proof fn lemma_calm_here(ls: Seq<Life>, hi: int, p: (int, int), j: int, e: int)
    requires
        all_calm(ls, hi),
        hi <= rank(p),
        p.1 <= 1,
        0 <= j < ls.len(),
        0 <= e < ls[j].acts.len(),
        ls[j].acts[e] == (Act::Tick { at: p.0 - 1 }),
    ensures
        forall|i: int| e <= i < ls[j].acts.len() ==> !is_rx(#[trigger] ls[j].acts[i]),
{
    reveal(all_calm);
    assert(calm(ls[j], hi));
    let a = ls[j].acts;
    assert forall|i: int| e <= i < a.len() implies !is_rx(#[trigger] a[i]) by {
        if e < i {
            assert(a[e] is Tick);
        }
    }
}

proof fn lemma_place_low(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        draws_once(run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        drawn_to(run, units, k) <= rank(place_of(run, units, k)),
        place_of(run, units, k).1 <= 1,
{
    lemma_place_of(run, units, k);
}

/// The acts of life `j` when a datagram's unit comes: after the clock read of its turn, act `e`, it heard nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_calm_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, ls: Seq<Life>, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        ls == led_of(run, units, k).0.ls,
        0 <= j < ls.len(),
        0 <= e < ls[j].acts.len(),
        ls[j].acts[e] == (Act::Tick { at: place_of(run, units, k).0 - 1 }),
    ensures
        forall|i: int| e <= i < ls[j].acts.len() ==> !is_rx(#[trigger] ls[j].acts[i]),
{
    lemma_calm_upto(h, cfg, run, units, k);
    assert(draws_once(run, units)) by {
        lemma_led_step(h, cfg, run, units, k);
    }
    lemma_place_low(run, units, k);
    lemma_calm_here(ls, drawn_to(run, units, k), place_of(run, units, k), j, e);
}

/// Acts that are none of what was received or fed to TLS leave the log's folds as they were.
pub proof fn lemma_deaf_norm(h: Seq<Ev>, a: Seq<Act>, e: int)
    requires
        0 <= e <= a.len(),
        forall|i: int| e <= i < a.len() ==> !is_rx(#[trigger] a[i]),
    ensures
        norm(raw(h, a)) == norm(raw(h, a.take(e))),
    decreases a.len(),
{
    if e == a.len() {
        assert(a.take(e) =~= a);
    } else {
        let b = a.drop_last();
        assert forall|i: int| e <= i < b.len() implies !is_rx(#[trigger] b[i]) by {
            assert(b[i] == a[i]);
        }
        lemma_deaf_norm(h, b, e);
        assert(b.take(e) =~= a.take(e));
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(!kept(raw(h, a).last()));
    }
}

} // verus!
