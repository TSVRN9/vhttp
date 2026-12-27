//! At every view of a run, wherever its client goes: the acts of a life acknowledged, lost and counted what the steps of its connection's recovery did
//! (`home_lasting::linked`), and below 1-RTT recovery's history has packets of CRYPTO alone (`all_low`). The acts that `pathed.rs` puts in say
//! nothing of recovery.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
use crate::exact::*;
use crate::fits_run::*;
use crate::home_ack::*;
use crate::home_cc::even;
use crate::home_end::*;
use crate::home_lasting::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::pathed_burst::{lemma_paths_cases, paths_in};
use crate::recs::{flights, tied};
use crate::home_cc::lemma_starts_flights;
use crate::home_rtt::lemma_unit_new;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::ld_aloft::n_sent;
use quic::api_spec::ld_anew::drawn;
use quic::api_spec::ld_caught::all_low;
use quic::api_spec::ld_run::{ld_ok, sents, LdRun};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The acts of a unit, woven
// =====================================================================================================================

/// The steps' acts joined; before the first act there is none, and no step decided.
proof fn lemma_linked_join(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, j: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        linked(a, r, i),
    ensures
        linked(join(a, run_acts(r, m, i, j)), r, j),
{
    if a.len() == 0 {
        assert(a =~= Seq::<Act>::empty());
        lemma_linked_none(r, j);
    } else {
        lemma_linked_steps(a, r, i, j, m);
    }
}

proof fn lemma_linked_put(a: Seq<Act>, y: Act, r: LdRun, i: int)
    requires
        linked(a, r, i),
    ensures
        linked(put(a, y), r, i),
{
    if !is_rec(y) {
        let ys = seq![moved(a, y)];
        assert(put(a, y) =~= a + ys);
        lemma_linked_more(a, ys, r, i);
    }
}

/// The acts of a unit up to its `n`th.
#[verifier::spinoff_prover]
pub proof fn lemma_linked_weave(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        linked(b, r, o),
        0 <= n <= xs.len(),
    ensures
        linked(weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n)),
    decreases n,
{
    let j = stop(r, tx, o, xs, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, b) + flights(h, xs.take(0)) =~= flights(h, b));
        lemma_linked_join(h, b, r, o, j, m);
    } else {
        let (a, y) = (weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        let i = stop(r, tx, o, xs, n - 1);
        lemma_linked_weave(h, r, tx, o, b, xs, m, n - 1);
        lemma_judged_weave(h, r, m, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
        lemma_flights_put(h, a, y);
        assert(flights(h, put(a, y)) =~= flights(h, b) + flights(h, xs.take(n)));
        lemma_linked_put(a, y, r, i);
        lemma_linked_join(h, put(a, y), r, i, j, m);
    }
}

/// ... and after it.
#[verifier::spinoff_prover]
proof fn lemma_linked_woven(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        linked(b, r, o),
    ensures
        linked(woven(r, m, tx, o, b, xs), r, r.steps.len() as int),
{
    let n = xs.len() as int;
    let fs = flights(h, b) + flights(h, xs);
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_linked_weave(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(xs.take(n) =~= xs);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_linked_join(h, weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n), r.steps.len() as int, m);
}

// =====================================================================================================================
// The acts that say where a connection sends
// =====================================================================================================================

/// One act more, and what was lost.
proof fn lemma_lost_push(a: Seq<Act>, x: Act, k: PacketKind, pn: u64)
    ensures
        is_lost(a.push(x), k, pn) == (is_lost(a, k, pn) || (x matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)),
{
    let b = a.push(x);
    if is_lost(a, k, pn) {
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
        assert(b[n] == a[n]);
    }
    if is_lost(b, k, pn) {
        let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
        assert(n < a.len() ==> a[n] == b[n]);
    }
    assert(b[a.len() as int] == x);
}

#[verifier::spinoff_prover]
proof fn lemma_turned_lost_one(a: Seq<Act>, i: int, y: Act, k: PacketKind, pn: u64)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        is_lost(turned(a, i, y), k, pn) == is_lost(a, k, pn),
        est_of(turned(a, i, y), k, pn) == est_of(a, k, pn),
    decreases a.len(),
{
    hide(turned);
    hide(is_lost);
    lemma_turned_last(a, i, y);
    if i == a.len() {
        lemma_lost_push(a, y, k, pn);
        assert(a.push(y).drop_last() =~= a);
    } else {
        let (b, c) = (a.drop_last(), turned(a.drop_last(), i, y));
        lemma_turned_lost_one(b, i, y, k, pn);
        assert(b.push(a.last()) =~= a);
        lemma_lost_push(b, a.last(), k, pn);
        lemma_lost_push(c, a.last(), k, pn);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

/// What was lost, and by what round trip.
proof fn lemma_turned_lost(a: Seq<Act>, i: int, y: Act)
    requires
        is_silent(y),
        0 <= i <= a.len(),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(turned(a, i, y), k, pn) == is_lost(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] est_of(turned(a, i, y), k, pn) == est_of(a, k, pn),
{
    hide(turned);
    hide(is_lost);
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(turned(a, i, y), k, pn) == is_lost(a, k, pn) by {
        lemma_turned_lost_one(a, i, y, k, pn);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] est_of(turned(a, i, y), k, pn) == est_of(a, k, pn) by {
        lemma_turned_lost_one(a, i, y, k, pn);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_turned_shown(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act, r: LdRun, o: int, n: int)
    requires
        is_silent(y),
        0 <= i <= a.len(),
        tallied(a, r, o),
        0 <= n < turned(a, i, y).len(),
        turned(a, i, y)[n] is Persist,
    ensures
        exists|v: int| v < o && #[trigger] shown_by(turned(a, i, y), r, n, v),
{
    let b = turned(a, i, y);
    reveal(tallied);
    let p = if n < i { n } else { n - 1 };
    assert(n != i);
    assert(a[p] == b[n]);
    let v = choose|v: int| v < o && #[trigger] shown_by(a, r, p, v);
    if n < i {
        assert(b.take(n) =~= a.take(n));
    } else {
        assert(b.take(n) =~= turned(a.take(p), i, y));
        lemma_turned_decided(h, a.take(p), i, y);
    }
    assert(shown_by(b, r, n, v));
}

#[verifier::spinoff_prover]
proof fn lemma_linked_turned(h: Seq<Ev>, a: Seq<Act>, i: int, y: Act, r: LdRun, o: int)
    requires
        is_silent(y),
        0 <= i <= a.len(),
        linked(a, r, o),
    ensures
        linked(turned(a, i, y), r, o),
{
    hide(turned);
    let b = turned(a, i, y);
    lemma_turned_decided(h, a, i, y);
    lemma_turned_lost(a, i, y);
    reveal(linked);
    assert(known(b, r, o)) by {
        reveal(known);
    }
    assert(tallied(b, r, o)) by {
        assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Persist implies exists|v: int| v < o && #[trigger] shown_by(b, r, n, v) by {
            lemma_turned_shown(h, a, i, y, r, o, n);
        }
        reveal(tallied);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_linked_paths(h: Seq<Ev>, a: Seq<Act>, f: Seq<Act>, r: LdRun, o: int)
    requires
        paths_in(a, f),
        linked(a, r, o),
    ensures
        linked(f, r, o),
{
    hide(turned);
    lemma_paths_cases(a, f);
    if f != a {
        if exists|i: int, y: Act| 0 <= i <= a.len() && is_silent(y) && f == #[trigger] turned(a, i, y) {
            let (i, y) = choose|i: int, y: Act| 0 <= i <= a.len() && is_silent(y) && f == #[trigger] turned(a, i, y);
            lemma_linked_turned(h, a, i, y, r, o);
        } else {
            let (i, y, z) = choose|i: int, y: Act, z: Act| 0 <= i <= a.len() && is_silent(y) && is_silent(z) && f == #[trigger] turned(turned(a, i, y), i + 1, z);
            lemma_turned_last(a, i, y);
            lemma_linked_turned(h, a, i, y, r, o);
            lemma_linked_turned(h, turned(a, i, y), i + 1, z, r, o);
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The acts of a life and the steps of its connection's recovery decided alike.
#[verifier::spinoff_prover]
pub proof fn lemma_linked_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        linked(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].q.h3s.conn.ld.steps.len() as int),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        let (r, m, tx) = (run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, units[i] is Transmit);
        if w.who.contains_key(c) {
            let j = w.who[c];
            lemma_open_went(h, cfg, run, units, i, c);
            lemma_linked_upto(h, cfg, run, units, i, c);
            let (b, e) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld);
            let (o, xs) = (e.steps.len() as int, w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            lemma_linked_on(b, e, r);
            lemma_linked_woven(h, r, tx, o, b, xs, m);
            lemma_linked_paths(h, woven(r, m, tx, o, b, xs), whole_of(run, units, k)[j], r, r.steps.len() as int);
        } else {
            lemma_linked_born(h, cfg, run, units, i, c);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_linked_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        linked(
            whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]],
            run[i + 1].slots[c].q.h3s.conn.ld,
            run[i + 1].slots[c].q.h3s.conn.ld.steps.len() as int,
        ),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let (r, m, j) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, w2.who[c]);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_in(h, old, u, new, w, w2, fs, c);
    lemma_unit_new(h, old, u, new, w, w2, c);
    assert(j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
    }
    let (b, xs) = (Seq::<Act>::empty(), w2.ls[j].acts.skip(0));
    assert(!old.slots.contains_key(c)) by {
        reveal(unit_at);
        if old.slots.contains_key(c) {
            assert(old.slots.dom().contains(c));
        }
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    assert(n_sent(r, 0) == 0) by {
        assert(r.steps.take(0) =~= Seq::empty());
        reveal_with_fuel(sents, 1);
    }
    lemma_linked_none(r, 0);
    lemma_linked_woven(h, r, u is Transmit, 0, b, xs, m);
    lemma_linked_paths(h, woven(r, m, u is Transmit, 0, b, xs), whole_of(run, units, i + 1)[j], r, r.steps.len() as int);
}

/// At every view, the packets below 1-RTT that recovery's history has are of CRYPTO alone.
#[verifier::spinoff_prover]
pub proof fn lemma_low_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        all_low(run[k].slots[c].q.h3s.conn.ld),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        if w.who.contains_key(c) {
            let j = w.who[c];
            lemma_open_went(h, cfg, run, units, i, c);
            lemma_low_upto(h, cfg, run, units, i, c);
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[k].slots[c].q.h3s.conn.ld);
            if units[i] is Transmit && units[i]->Transmit_slot == c {
                lemma_open_polled(h, cfg, run, units, i, c);
                lemma_polls_low(e, r);
            } else {
                if units[i] is Transmit {
                    lemma_transmit_acts(h, cfg, run, units, i, j);
                    lemma_unit_at(h, cfg, run, units, i);
                    assert(world_ok(run[i], w)) by {
                        reveal(unit_at);
                    }
                    lemma_alone(run[i], w, units[i]->Transmit_slot, c);
                }
                let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
                lemma_unit_unsent(h, cfg, run, units, i, j, w.ls[j].acts.len() as int);
                lemma_unflown(h, xs);
                assert(n_sent(r, e.steps.len() as int) == flights(h, whole_of(run, units, i)[j]).len()) by {
                    reveal(even);
                }
                lemma_still_low(h, e, r, units[i] is Transmit, whole_of(run, units, i)[j], xs, run[k].slots[c].addrs);
            }
        } else {
            lemma_low_born(h, cfg, run, units, i, c);
        }
    }
}

} // verus!
