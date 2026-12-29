//! The unit that ends a connection (`tabled`, row echo-held-records): its whole life is woven with recovery's acts for the datagrams sent
//! while it was open, and every close stands after them. Apart so that its solver holds only its own.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::decided::agrees;
use crate::exact::*;
use crate::gens::chain_acts;
use crate::judged_run::{judged_at, lemma_end_starts, lemma_judged_upto, lemma_flights_strip, lemma_flights_cat, lemma_judged_woven, lemma_polls_woven, lemma_unit_at, poll_added, starts_at};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::{acts_in, lemma_flights_on};
#[cfg(verus_keep_ghost)]
use crate::recs::{flights, tied};
use crate::recovered::Rec;
use crate::strip::{is_rec, starts, strip};
use crate::tabled::{lemma_closed_keeps, lemma_life_here, lemma_put_sends, lemma_sent_so_far, lemma_sents_strip, lemma_unit_acts};
use crate::tabled_chain::{based, both_full, lemma_dgram_reasoned};
use crate::theorem::*;
use crate::woven::{ending_unit, lemma_wholes_upto, put_all, whole, whole_next, whole_of, wholes, woven};
#[cfg(verus_keep_ghost)]
use crate::woven::end_ld;
use quic::api_spec::ld_run::{ld_ok, sents as sents_of, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::polls_on;
use quic::datagram::{PathId, SpecOutPacket};
use quic::route::ConnId;
use quictls::api::*;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::why_known::why_so;

verus! {

/// The view's whole list agrees with the recovery of a connection open at it.
#[verifier::spinoff_prover]
pub proof fn lemma_view_agrees(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n <= units.len(),
        led_of(run, units, n).0.who.contains_key(c),
        run[n].slots.contains_key(c),
    ensures
        ({
            let e = run[n].slots[c].q.h3s.conn;
            e.v_phase_spec() is Open ==> agrees(whole_of(run, units, n)[led_of(run, units, n).0.who[c]], e.ld, e.ld.steps.len() as int)
        }),
{
    hide(server_ok_run);
    crate::judged_run::lemma_judged_upto(h, cfg, run, units, n);
    reveal(judged_at);
    assert(run[n].slots.dom().contains(c));
}

/// The view's own whole list, before the unit's first datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_based0(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
    ensures
        based(run, units, ls, n, c, now, chain, whole_of(run, units, n)[led_of(run, units, n).0.who[c]], 0),
{
    hide(server_ok_run);
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(w.who.contains_key(c)) by {
        lemma_unit_acts(h, cfg, run, units, n, c, now);
    }
    let j = w.who[c];
    lemma_life_here(h, cfg, run, units, ls, n, c);
    let (a, b) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    assert(old.hist.len() <= new.hist.len() && chain[0] == old.slots[c].q) by {
        crate::tabled_chain::lemma_shape(old, c, now, new, chain, paths);
    }
    lemma_view_agrees(h, cfg, run, units, n, c);
    crate::tabled_chain::lemma_based_zero(run, units, ls, n, c, now, chain, a, b);
}

/// The unit that ends a connection: its whole life is the view's with what recovery did for the datagrams sent while it was open, and
/// after those the rest of the datagrams, every close among them.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_shape(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>) -> (r: (Seq<Act>, int))
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
    ensures
        ({
            let (g, lo) = r;
            let j = led_of(run, units, n).0.who[c];
            let (a, b, xs) = (led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], chain_acts(run[n], c, now, run[n + 1]));
            &&& based(run, units, ls, n, c, now, chain, g, lo)
            &&& lo <= xs.len()
            &&& whole_of(run, units, n + 1)[j] == g + xs.subrange(lo, xs.len() as int)
            &&& why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], a + xs.take(lo), g)), chain[lo])
            &&& sents(g) == sents(b) + sents(xs.take(lo))
            &&& forall|y: int| 0 <= y < lo ==> !has_close((#[trigger] xs[y])->Sent_ps)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let fs = whole_of(run, units, n);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, fs[j]);
    let xs = chain_acts(old, c, now, new);
    let kn = new.hist.len() - old.hist.len();
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    lemma_based0(h, cfg, run, units, ls, n, c, now, chain, paths);
    lemma_life_here(h, cfg, run, units, ls, n, c);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    crate::tabled_chain::lemma_shape(old, c, now, new, chain, paths);
    assert(xs.take(0) =~= Seq::<Act>::empty() && a + xs.take(0) =~= a && xs.subrange(0, xs.len() as int) =~= xs);
    assert(sents(Seq::<Act>::empty()) =~= Seq::empty()) by {
        reveal_with_fuel(sents, 1);
    }
    assert(sents(b) =~= sents(b) + sents(xs.take(0)));
    assert(w2.ls[j].acts.skip(w.ls[j].acts.len() as int) =~= xs);
    lemma_put_sends(b, xs);
    let e = old.slots[c].q.h3s.conn;
    if !(e.v_phase_spec() is Open) {
        crate::challenged::lemma_leader(new, w2, c);
        assert(whole_of(run, units, n + 1) == whole_next(old, u, new, w, w2, fs));
        reveal(whole_next);
        return (b, 0);
    }
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, n, c);
    let m = a.len() as int;
    if y.n <= m {
        return (b, 0);
    }
    let k = y.n - m;
    let zs = xs.take(k);
    let g = woven(y.r, y.addrs, true, e.ld.steps.len() as int, b, zs);
    assert(k <= kn);
    assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
        assert(zs[i] == xs[i]);
    }
    assert forall|i: int| 0 <= i < xs.skip(k).len() implies (#[trigger] xs.skip(k)[i]) is Sent by {
        assert(xs.skip(k)[i] == xs[k + i]);
    }
    lemma_put_sends(g, xs.skip(k));
    assert(xs.skip(k) =~= xs.subrange(k, xs.len() as int));
    // strip and sends
    crate::woven::lemma_woven_strip(y.r, y.addrs, true, e.ld.steps.len() as int, b, zs);
    crate::woven::lemma_strip_cat(a, zs);
    crate::woven::lemma_strip_cat(b, zs);
    let az = a + zs;
    assert(strip(g) == strip(az));
    assert(starts(az)) by {
        assert(az[0] == a[0]);
    }
    lemma_sents_strip(g);
    lemma_sents_strip(b + zs);
    lemma_sents_more(b, zs);
    assert(sents(g) == sents(b) + sents(zs));
    // no close among the datagrams sent while open
    lemma_split_open(h, cfg, run, units, ls, n, c, now, chain, paths, k);
    // the state behind them
    assert(w2.ls[j].acts == a + xs);
    lemma_split_flights(h, cfg, run, units, n, c, now, k);
    lemma_split_starts(h, cfg, run, units, n, c, now, y.r, y.addrs, k);
    lemma_split_judged(h, y.r, y.addrs, e.ld.steps.len() as int, b, zs);
    crate::tabled_chain::lemma_based_new(run, units, ls, n, c, now, chain, g, k, a, b, xs);
    crate::tabled_chain::lemma_open_why(chain[k], both_full(h, cfg, ls[j], whole(run, units, ls)[j], az, g));
    (g, k)
}

/// The history that the unit left and the whole run's hold the same packets of the life, after `k` of the datagrams.
#[verifier::spinoff_prover]
pub proof fn lemma_split_hist(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        led_of(run, units, n).0.who.contains_key(c),
        ({
            let j = led_of(run, units, n).0.who[c];
            let (a, a2) = (led_of(run, units, n).0.ls[j].acts, led_of(run, units, n + 1).0.ls[j].acts);
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            &&& 0 <= j < led_of(run, units, n).0.ls.len() && a2 == a + xs
            &&& 0 <= k <= xs.len()
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let az = led_of(run, units, n).0.ls[j].acts + chain_acts(run[n], c, now, run[n + 1]).take(k);
            flights(run[n + 1].hist, az) == flights(h, az)
        }),
{
    hide(server_ok_run);
    let new = run[n + 1];
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let j = w.who[c];
    let az = w.ls[j].acts + chain_acts(run[n], c, now, run[n + 1]).take(k);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    assert(new.hist.is_prefix_of(h)) by {
        crate::taken::lemma_prefix(h, cfg, run, units, n + 1);
    }
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(w2.who == w.who && w2.ls.len() == w.ls.len()) by {
        lemma_unit_acts(h, cfg, run, units, n, c, now);
    }
    assert(acts_in(new.hist, w2.ls[j].acts)) by {
        crate::recs::lemma_owned_in(new, w2, j);
    }
    lemma_in_prefix(new.hist, h, w.ls[j].acts, chain_acts(run[n], c, now, run[n + 1]), k, w2.ls[j].acts);
}

/// The acts with a beginning of what a unit added are within the history that the whole is within.
pub proof fn lemma_in_prefix(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, xs: Seq<Act>, k: int, b: Seq<Act>)
    requires
        h.is_prefix_of(h2),
        acts_in(h, b),
        b == a + xs,
        0 <= k <= xs.len(),
    ensures
        acts_in(h, a + xs.take(k)),
        flights(h, a + xs.take(k)) == flights(h2, a + xs.take(k)),
{
    let c = a + xs.take(k);
    assert forall|i: int, at: int| 0 <= i < c.len() && #[trigger] takes(c[i], at) implies 0 <= at < h.len() by {
        assert(c[i] == b[i]);
        assert(takes(b[i], at));
    }
    assert(c.take(c.len() as int) =~= c);
    lemma_flights_on(h, h2, c, c);
}


/// The history's packets, after the datagrams sent while open, are the view's whole acts' and those of the datagrams.
#[verifier::spinoff_prover]
pub proof fn lemma_split_flights(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        led_of(run, units, n).0.who.contains_key(c),
        ({
            let j = led_of(run, units, n).0.who[c];
            let (a, a2) = (led_of(run, units, n).0.ls[j].acts, led_of(run, units, n + 1).0.ls[j].acts);
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            &&& 0 <= j < led_of(run, units, n).0.ls.len() && a2 == a + xs
            &&& 0 <= k <= xs.len()
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let (a, a2) = (led_of(run, units, n).0.ls[j].acts, led_of(run, units, n + 1).0.ls[j].acts);
            let b = whole_of(run, units, n)[j];
            let zs = chain_acts(run[n], c, now, run[n + 1]).take(k);
            flights(run[n + 1].hist, a2.take(a.len() + k)) == flights(h, b) + flights(h, zs)
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let fs = whole_of(run, units, n);
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, fs[j]);
    let xs = chain_acts(old, c, now, new);
    let zs = xs.take(k);
    let az = a + zs;
    assert(w2.ls[j].acts.take(a.len() + k) =~= az);
    lemma_split_hist(h, cfg, run, units, n, c, now, k);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    assert(strip(b) == strip(a)) by {
        reveal(wholes);
    }
    crate::woven::lemma_strip_cat(a, zs);
    crate::woven::lemma_strip_cat(b, zs);
    lemma_flights_strip(h, az);
    lemma_flights_strip(h, b + zs);
    lemma_flights_cat(h, b, zs);
}

/// What the transmit's weaving starts from, for the datagrams sent while open.
#[verifier::spinoff_prover]
pub proof fn lemma_split_starts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64, r: LdRun,
    m: Map<PathId, Addr>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        led_of(run, units, n).0.who.contains_key(c),
        run[n].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= k <= chain_acts(run[n], c, now, run[n + 1]).len(),
        end_ld(run[n], now, run[n + 1], c) == r,
        ({
            let j = led_of(run, units, n).0.who[c];
            let zs = chain_acts(run[n], c, now, run[n + 1]).take(k);
            tied(sents_of(r.steps), flights(h, whole_of(run, units, n)[j]) + flights(h, zs), m)
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let zs = chain_acts(run[n], c, now, run[n + 1]).take(k);
            starts_at(h, r, true, run[n].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, n)[j], zs, m)
        }),
{
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let fs = whole_of(run, units, n);
    let j = w.who[c];
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, n);
    lemma_judged_upto(h, cfg, run, units, n);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    assert(ending_unit(old, new, c)) by {
        assert(old.slots.dom().contains(c));
    }
    lemma_end_starts(h, old, u, new, w, w2, fs, c);
    reveal(starts_at);
}

/// The acts woven for the datagrams sent while open agree with the state behind them, and add only recovery's and sends.
#[verifier::spinoff_prover]
pub proof fn lemma_split_judged(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, zs: Seq<Act>)
    requires
        starts_at(h, r, true, o, b, zs, m),
        polls_on(r, o),
        forall|i: int| 0 <= i < zs.len() ==> (#[trigger] zs[i]) is Sent,
    ensures
        ({
            let g = woven(r, m, true, o, b, zs);
            &&& agrees(g, r, r.steps.len() as int)
            &&& forall|i: int| b.len() <= i < g.len() ==> crate::settling::tame(#[trigger] g[i])
        }),
{
    reveal(crate::home_full::puts_all);
    reveal(crate::home_full::goes_on);
    lemma_judged_woven(h, r, m, true, o, b, zs, m);
    let q = |x: Act| crate::settling::tame(x);
    assert(crate::home_full::puts_all(zs, q)) by {
        assert forall|i: int, x: Seq<Act>| 0 <= i < zs.len() && !is_rec(zs[i]) implies q(#[trigger] crate::woven::moved(x, zs[i])) by {
            assert(zs[i] is Sent);
        }
    }
    assert forall|x: Act| #[trigger] poll_added(x) implies q(x) by {}
    assert(0 <= o <= r.steps.len()) by {
        reveal(starts_at);
    }
    lemma_polls_woven(r, m, o, b, zs, q);
    let g = woven(r, m, true, o, b, zs);
    assert(crate::home_full::goes_on(b, g, q));
    assert forall|i: int| b.len() <= i < g.len() implies crate::settling::tame(#[trigger] g[i]) by {
        assert(q(g[i]));
    }
}

/// A transmit's slot is the view's.
pub proof fn lemma_has_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
    ensures
        run[n].slots.contains_key(c),
{
    lemma_unit_acts(h, cfg, run, units, n, c, now);
}

/// A datagram that a connection still open behind it sent after others: none of those had a close.
#[verifier::spinoff_prover]
pub proof fn lemma_no_close_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, k: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= i < k <= run[n + 1].hist.len() - run[n].hist.len(),
        chain[k].h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
    ensures
        !has_close(chain_acts(run[n], c, now, run[n + 1])[i]->Sent_ps),
{
    hide(server_ok_run);
    if has_close(chain_acts(run[n], c, now, run[n + 1])[i]->Sent_ps) {
        lemma_close_shuts(h, cfg, run, units, ls, n, c, now, chain, paths, i);
        lemma_closed_keeps((false, false), run[n], c, now, run[n + 1], chain, paths, i + 1, k);
    }
}

/// The state behind a datagram with a close is not open.
#[verifier::spinoff_prover]
pub proof fn lemma_close_shuts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= i < run[n + 1].hist.len() - run[n].hist.len(),
        has_close(chain_acts(run[n], c, now, run[n + 1])[i]->Sent_ps),
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
    ensures
        !(chain[i + 1].h3s.conn.v_phase_spec() is Open),
{
    hide(server_ok_run);
    let (old, new) = (run[n], run[n + 1]);
    let w = led_of(run, units, n).0;
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    lemma_based0(h, cfg, run, units, ls, n, c, now, chain, paths);
    lemma_from_view(old, c, now, new, chain, paths, a);
    lemma_dgram_reasoned(h, cfg, run, units, ls, n, c, now, chain, paths, b, 0, i);
}

/// The unit starts from the view's connection, and the plain list before its first datagram is the view's.
pub proof fn lemma_from_view(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>)
    requires
        sends_chain(old, c, now, new, chain, paths),
    ensures
        chain[0] == old.slots[c].q,
        a + chain_acts(old, c, now, new).take(0) == a,
{
    crate::tabled_chain::lemma_shape(old, c, now, new, chain, paths);
    assert(a + chain_acts(old, c, now, new).take(0) =~= a);
}

/// The state that a transmit's `k`-th datagram left, where recovery's history was taken from it, is open.
#[verifier::spinoff_prover]
pub proof fn lemma_ran_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        run[n].slots.contains_key(c),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        0 < k <= run[n + 1].hist.len() - run[n].hist.len(),
        crate::rooms::ran(chain, k),
    ensures
        chain[k].h3s.conn.v_phase_spec() is Open,
{
    hide(server_ok_run);
    let (old, new) = (run[n], run[n + 1]);
    let h0 = old.hist.len() as int;
    crate::tabled_chain::lemma_shape(old, c, now, new, chain, paths);
    assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, 0));
    crate::tabled_chain::lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, 0);
    crate::aborted::lemma_begins(h, cfg, run, units, n, c, now, chain[1], paths[0], ev_data(new.hist[h0]));
    crate::aborted::lemma_chain_hearing(old, c, now, new, chain, paths, k - 1);
    assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, k - 1));
    crate::tabled_chain::lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, k - 1);
    quictls::hearing::lemma_hearing_transmit(chain[k - 1], now, chain[k], Some(paths[k - 1]), ev_data(new.hist[h0 + k - 1]));
}

/// No datagram that the unit sent while the connection stayed open has a close.
#[verifier::spinoff_prover]
pub proof fn lemma_split_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 < k <= run[n + 1].hist.len() - run[n].hist.len(),
        crate::rooms::ran(chain, k),
        ({
            let j = led_of(run, units, n).0.who[c];
            why_so(false, (true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j])),
                run[n].slots[c].q)
        }),
    ensures
        chain[k].h3s.conn.v_phase_spec() is Open,
        forall|i: int| 0 <= i < k ==> !has_close((#[trigger] chain_acts(run[n], c, now, run[n + 1])[i])->Sent_ps),
{
    hide(server_ok_run);
    assert(run[n].slots.contains_key(c)) by {
        lemma_has_slot(h, cfg, run, units, n, c, now);
    }
    lemma_ran_open(h, cfg, run, units, n, c, now, chain, paths, k);
    assert forall|i: int| 0 <= i < k implies !has_close((#[trigger] chain_acts(run[n], c, now, run[n + 1])[i])->Sent_ps) by {
        lemma_no_close_at(h, cfg, run, units, ls, n, c, now, chain, paths, k, i);
    }
}

} // verus!
