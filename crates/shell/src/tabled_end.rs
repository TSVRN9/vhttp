//! The unit that ends a connection (`tabled`): its whole life is woven with recovery's acts for the datagrams sent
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
use crate::blind_rest::alike;
use crate::strip::{is_rec, starts, strip};
use crate::tabled::{lemma_closed_keeps, lemma_life_here, lemma_put_sends, lemma_sent_so_far, lemma_sents_strip, lemma_unit_acts};
use crate::tabled_chain::{based, slot_why, both_full, lemma_dgram_reasoned};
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

/// Lists and their beginnings: what is left of them when none of the unit's datagrams is counted in.
pub proof fn lemma_none_taken(a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>)
    ensures
        a + xs.take(0) == a,
        xs.subrange(0, xs.len() as int) == xs,
        sents(b) == sents(b) + sents(xs.take(0)),
{
    assert(xs.take(0) =~= Seq::<Act>::empty());
    assert(a + xs.take(0) =~= a);
    assert(xs.subrange(0, xs.len() as int) =~= xs);
    assert(sents(Seq::<Act>::empty()) =~= Seq::empty()) by {
        reveal_with_fuel(sents, 1);
    }
    assert(sents(b) =~= sents(b) + sents(xs.take(0)));
}

pub proof fn lemma_has_who(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
    ensures
        led_of(run, units, n).0.who.contains_key(c),
{
    lemma_unit_acts(h, cfg, run, units, n, c, now);
}

/// What a unit's turn makes of the whole list of a connection shut before and after it.
pub proof fn lemma_next_shut(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= w2.who[c] < w.ls.len(),
        w2.who[c] < w2.ls.len(),
        crate::lives::led(w2, w2.who[c]),
        crate::wrote::leader(w2, w2.who[c]) == c,
    ensures
        whole_next(old, u, new, w, w2, fs)[w2.who[c]] == put_all(fs[w2.who[c]], w2.ls[w2.who[c]].acts.skip(w.ls[w2.who[c]].acts.len() as int)),
{
    reveal(whole_next);
}

/// A connection already shut: its transmit weaves nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_shape_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        !(run[n].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            whole_of(run, units, n + 1)[j] == put_all(whole_of(run, units, n)[j], chain_acts(run[n], c, now, run[n + 1]))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[n], units[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    let fs = whole_of(run, units, n);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    let j = w.who[c];
    let xs = chain_acts(old, c, now, new);
    lemma_skip_added(w.ls[j].acts, xs, w2.ls[j].acts);
    crate::challenged::lemma_leader(new, w2, c);
    assert(whole_of(run, units, n + 1) == whole_next(old, u, new, w, w2, fs));
    lemma_next_shut(old, u, new, w, w2, fs, c);
}

/// A unit that began on a connection no longer open passed through no open state.
pub proof fn lemma_shut_last(run: Seq<SpecServer>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        !(run[n].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        crate::tabled_chain::last_open(run, n, c, chain, 0),
{
    let (old, new) = (run[n], run[n + 1]);
    crate::tabled_chain::lemma_shape(old, c, now, new, chain, paths);
    assert forall|i: int| 0 < i <= new.hist.len() - old.hist.len() implies !((#[trigger] chain[i]).h3s.conn.v_phase_spec() is Open) by {
        crate::tabled::lemma_closed_keeps((false, false), old, c, now, new, chain, paths, 0, i);
    }
}

/// Nothing woven: the unit's datagrams stand after the view's whole list.
#[verifier::spinoff_prover]
pub proof fn lemma_shape_plain(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
        }),
        ({
            let j = led_of(run, units, n).0.who[c];
            ||| whole_of(run, units, n + 1)[j] == put_all(whole_of(run, units, n)[j], chain_acts(run[n], c, now, run[n + 1]))
            ||| run[n].slots[c].q.h3s.conn.v_phase_spec() is Open && !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
                && whole_of(run, units, n + 1)[j] == put_all(whole_of(run, units, n)[j], led_of(run, units, n + 1).0.ls[j].acts.skip(led_of(run, units, n).0.ls[j].acts.len() as int))
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let (a, b, xs) = (led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], chain_acts(run[n], c, now, run[n + 1]));
            &&& based(run, units, ls, n, c, now, chain, b, 0)
            &&& 0 <= xs.len()
            &&& whole_of(run, units, n + 1)[j] == b + xs.subrange(0, xs.len() as int)
            &&& slot_why(h, cfg, ls[j], whole(run, units, ls)[j], a + xs.take(0), b, chain[0])
            &&& sents(b) == sents(b) + sents(xs.take(0))
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    lemma_based0(h, cfg, run, units, ls, n, c, now, chain, paths);
    lemma_none_taken(a, b, xs);
    lemma_skip_added(a, xs, w2.ls[j].acts);
    lemma_put_sends(b, xs);
    lemma_from_view(old, c, now, new, chain, paths, a);
}

pub proof fn lemma_skip_added(a: Seq<Act>, xs: Seq<Act>, a2: Seq<Act>)
    requires
        a2 == a + xs,
    ensures
        a2.skip(a.len() as int) == xs,
{
    assert(a2.skip(a.len() as int) =~= xs);
}

/// The unit's datagrams cut at `k`: those after stand as they are.
pub proof fn lemma_cut_sends(a: Seq<Act>, xs: Seq<Act>, g: Seq<Act>, k: int)
    requires
        0 <= k <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        forall|i: int| 0 <= i < xs.take(k).len() ==> (#[trigger] xs.take(k)[i]) is Sent,
        put_all(g, xs.skip(k)) == g + xs.subrange(k, xs.len() as int),
{
    assert forall|i: int| 0 <= i < xs.take(k).len() implies (#[trigger] xs.take(k)[i]) is Sent by {
        assert(xs.take(k)[i] == xs[i]);
    }
    assert forall|i: int| 0 <= i < xs.skip(k).len() implies (#[trigger] xs.skip(k)[i]) is Sent by {
        assert(xs.skip(k)[i] == xs[k + i]);
    }
    lemma_put_sends(g, xs.skip(k));
    assert(xs.skip(k) =~= xs.subrange(k, xs.len() as int));
}

/// The woven list and the plain acts with the first `k` datagrams are one but for recovery's, and send the same.
pub proof fn lemma_cut_alike(l: Life, mm: Life, a: Seq<Act>, b: Seq<Act>, zs: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, o: int)
    requires
        alike(l, mm, a, b),
        a.len() > 0,
    ensures
        ({
            let g = woven(r, addrs, true, o, b, zs);
            alike(l, mm, a + zs, g) && sents(g) == sents(b) + sents(zs) && b.is_prefix_of(g)
        }),
{
    let g = woven(r, addrs, true, o, b, zs);
    crate::woven::lemma_woven_strip(r, addrs, true, o, b, zs);
    crate::woven::lemma_strip_cat(a, zs);
    crate::woven::lemma_strip_cat(b, zs);
    let az = a + zs;
    assert(strip(g) == strip(az));
    assert(starts(az)) by {
        assert(az[0] == a[0]);
    }
    lemma_sents_strip(g);
    lemma_sents_strip(b + zs);
    crate::outs::lemma_sents_more(b, zs);
}

/// The weaving's start, from what recovery's history is tied to: the packets of the history that the unit left.
#[verifier::spinoff_prover]
pub proof fn lemma_split_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId, now: u64, r: LdRun,
    m: Map<PathId, Addr>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        led_of(run, units, n).0.who.contains_key(c),
        run[n].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= k <= chain_acts(run[n], c, now, run[n + 1]).len(),
        end_ld(run[n], now, run[n + 1], c) == r,
        ({
            let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
            let j = w.who[c];
            let (a, a2) = (w.ls[j].acts, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && a2 == a + chain_acts(run[n], c, now, run[n + 1])
            &&& tied(sents_of(r.steps), flights(run[n + 1].hist, a2.take(a.len() + k)), m)
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let zs = chain_acts(run[n], c, now, run[n + 1]).take(k);
            starts_at(h, r, true, run[n].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, n)[j], zs, m)
        }),
{
    hide(server_ok_run);
    lemma_split_flights(h, cfg, run, units, n, c, now, k);
    lemma_split_starts(h, cfg, run, units, n, c, now, r, m, k);
}

/// The woven list, after the first `k` datagrams, is what the chain of states asks of one (`based`).
#[verifier::spinoff_prover]
pub proof fn lemma_woven_based(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, r: LdRun, addrs: Map<PathId, Addr>, o: int, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, k: int)
    requires
        a == led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts,
        b == whole_of(run, units, n)[led_of(run, units, n).0.who[c]],
        xs == chain_acts(run[n], c, now, run[n + 1]),
        0 <= k <= run[n + 1].hist.len() - run[n].hist.len(),
        0 <= k <= xs.len(),
        forall|i: int| 0 <= i < xs.take(k).len() ==> (#[trigger] xs.take(k)[i]) is Sent,
        starts_at(h, r, true, o, b, xs.take(k), addrs),
        polls_on(r, o),
        r == chain[k].h3s.conn.ld,
        ({
            let j = led_of(run, units, n).0.who[c];
            let g = woven(r, addrs, true, o, b, xs.take(k));
            alike(ls[j], whole(run, units, ls)[j], a + xs.take(k), g) && b.is_prefix_of(g)
        }),
    ensures
        based(run, units, ls, n, c, now, chain, woven(r, addrs, true, o, b, xs.take(k)), k),
{
    hide(chain_acts);
    hide(woven);
    lemma_split_judged(h, r, addrs, o, b, xs.take(k));
    crate::tabled_chain::lemma_based_new(run, units, ls, n, c, now, chain, woven(r, addrs, true, o, b, xs.take(k)), k, a, b, xs);
}

/// The list woven for the first `k` datagrams is based, and like the plain list.
#[verifier::spinoff_prover]
pub proof fn lemma_woven_list(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, r: LdRun, addrs: Map<PathId, Addr>, o: int, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        led_of(run, units, n).0.who.contains_key(c),
        0 <= led_of(run, units, n).0.who[c] < led_of(run, units, n).0.ls.len(),
        a == led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts,
        led_of(run, units, n + 1).0.ls[led_of(run, units, n).0.who[c]].acts == a + xs,
        b == whole_of(run, units, n)[led_of(run, units, n).0.who[c]],
        xs == chain_acts(run[n], c, now, run[n + 1]),
        0 <= k <= run[n + 1].hist.len() - run[n].hist.len(),
        k <= xs.len(),
        forall|i: int| 0 <= i < xs.take(k).len() ==> (#[trigger] xs.take(k)[i]) is Sent,
        r == chain[k].h3s.conn.ld,
        end_ld(run[n], now, run[n + 1], c) == r,
        o == run[n].slots[c].q.h3s.conn.ld.steps.len(),
        run[n].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        tied(sents_of(r.steps), flights(run[n + 1].hist, led_of(run, units, n + 1).0.ls[led_of(run, units, n).0.who[c]].acts.take(a.len() + k)), addrs),
        polls_on(r, o),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let g = woven(r, addrs, true, o, b, xs.take(k));
            &&& based(run, units, ls, n, c, now, chain, g, k)
            &&& sents(g) == sents(b) + sents(xs.take(k))
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, n).0.who[c];
    let zs = xs.take(k);
    lemma_view_alike(h, cfg, run, units, ls, n, c);
    lemma_cut_alike(ls[j], whole(run, units, ls)[j], a, b, zs, r, addrs, o);
    lemma_split_from(h, cfg, run, units, n, c, now, r, addrs, k);
    lemma_woven_based(h, run, units, ls, n, c, now, chain, r, addrs, o, a, b, xs, k);
}

/// What holds of the list woven for the first `k` datagrams, at the state behind them.
#[verifier::spinoff_prover]
pub proof fn lemma_woven_side(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, r: LdRun, addrs: Map<PathId, Addr>, o: int, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, k: int)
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
        led_of(run, units, n).0.who.contains_key(c),
        0 <= led_of(run, units, n).0.who[c] < led_of(run, units, n).0.ls.len(),
        a == led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts,
        led_of(run, units, n + 1).0.ls[led_of(run, units, n).0.who[c]].acts == a + xs,
        b == whole_of(run, units, n)[led_of(run, units, n).0.who[c]],
        xs == chain_acts(run[n], c, now, run[n + 1]),
        0 < k <= run[n + 1].hist.len() - run[n].hist.len(),
        k <= xs.len(),
        forall|i: int| 0 <= i < xs.take(k).len() ==> (#[trigger] xs.take(k)[i]) is Sent,
        crate::rooms::ran(chain, k),
        r == chain[k].h3s.conn.ld,
        end_ld(run[n], now, run[n + 1], c) == r,
        o == run[n].slots[c].q.h3s.conn.ld.steps.len(),
        run[n].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        tied(sents_of(r.steps), flights(run[n + 1].hist, led_of(run, units, n + 1).0.ls[led_of(run, units, n).0.who[c]].acts.take(a.len() + k)), addrs),
        polls_on(r, o),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], a, b, run[n].slots[c].q)
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let g = woven(r, addrs, true, o, b, xs.take(k));
            &&& based(run, units, ls, n, c, now, chain, g, k)
            &&& slot_why(h, cfg, ls[j], whole(run, units, ls)[j], a + xs.take(k), g, chain[k])
            &&& sents(g) == sents(b) + sents(xs.take(k))
            &&& forall|i: int| 0 <= i < k ==> !has_close((#[trigger] xs[i])->Sent_ps)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, n).0.who[c];
    let zs = xs.take(k);
    let g = woven(r, addrs, true, o, b, zs);
    lemma_woven_list(h, cfg, run, units, ls, n, c, now, chain, r, addrs, o, a, b, xs, k);
    lemma_split_open(h, cfg, run, units, ls, n, c, now, chain, paths, k);
    crate::tabled_chain::lemma_slot_open(h, cfg, ls[j], whole(run, units, ls)[j], a + zs, g, chain[k]);
}

/// Recovery's acts woven for the datagrams sent while the connection was open.
#[verifier::spinoff_prover]
pub proof fn lemma_shape_woven(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, y: Rec) -> (g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        one_clock(h),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        run[n].slots.contains_key(c),
        led_of(run, units, n).0.who.contains_key(c),
        run[n].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
        }),
        ({
            let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
            let (j, e) = (w.who[c], run[n].slots[c].q.h3s.conn);
            let (m, a, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts, whole_of(run, units, n)[j]);
            let xs = a.skip(m);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& y.n > m && y.n <= a.len() && y.addrs == run[n].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld)
            &&& tied(sents_of(y.r.steps), flights(run[n + 1].hist, a.take(y.n)), y.addrs) && polls_on(y.r, e.ld.steps.len() as int)
            &&& crate::rooms::ran(chain, y.n - m)
            &&& y.r == chain[y.n - m].h3s.conn.ld
            &&& y.n - m <= run[n + 1].hist.len() - run[n].hist.len()
            &&& end_ld(run[n], now, run[n + 1], c) == y.r
            &&& whole_of(run, units, n + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, b, xs.take(y.n - m)), xs.skip(y.n - m))
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let (a, b, xs) = (led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], chain_acts(run[n], c, now, run[n + 1]));
            let lo = y.n - a.len();
            &&& based(run, units, ls, n, c, now, chain, g, lo)
            &&& lo <= xs.len()
            &&& whole_of(run, units, n + 1)[j] == g + xs.subrange(lo, xs.len() as int)
            &&& slot_why(h, cfg, ls[j], whole(run, units, ls)[j], a + xs.take(lo), g, chain[lo])
            &&& sents(g) == sents(b) + sents(xs.take(lo))
            &&& forall|i: int| 0 <= i < lo ==> !has_close((#[trigger] xs[i])->Sent_ps)
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[n], run[n + 1]);
    let (w, w2) = (led_of(run, units, n).0, led_of(run, units, n + 1).0);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, whole_of(run, units, n)[j]);
    let xs = chain_acts(old, c, now, new);
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    let k = y.n - a.len();
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let zs = xs.take(k);
    let g = woven(y.r, y.addrs, true, o, b, zs);
    lemma_skip_added(a, xs, w2.ls[j].acts);
    lemma_cut_sends(a, xs, g, k);
    assert(w2.ls[j].acts == a + xs);
    assert(a.len() + k == y.n);
    assert(0 <= k <= xs.len());
    lemma_woven_side(h, cfg, run, units, ls, n, c, now, chain, paths, y.r, y.addrs, o, a, b, xs, k);
    g
}

/// The view's plain and whole lists are one but for recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_view_alike(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n <= units.len(),
        led_of(run, units, n).0.who.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let a = led_of(run, units, n).0.ls[j].acts;
            alike(ls[j], whole(run, units, ls)[j], a, whole_of(run, units, n)[j]) && a.len() > 0
        }),
{
    hide(server_ok_run);
    lemma_life_here(h, cfg, run, units, ls, n, c);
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
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
        }),
    ensures
        ({
            let (g, lo) = r;
            let j = led_of(run, units, n).0.who[c];
            let (a, b, xs) = (led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], chain_acts(run[n], c, now, run[n + 1]));
            &&& crate::tabled_chain::last_open(run, n, c, chain, lo)
            &&& based(run, units, ls, n, c, now, chain, g, lo)
            &&& lo <= xs.len()
            &&& whole_of(run, units, n + 1)[j] == g + xs.subrange(lo, xs.len() as int)
            &&& slot_why(h, cfg, ls[j], whole(run, units, ls)[j], a + xs.take(lo), g, chain[lo])
            &&& sents(g) == sents(b) + sents(xs.take(lo))
            &&& forall|y: int| 0 <= y < lo ==> !has_close((#[trigger] xs[y])->Sent_ps)
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[n], run[n + 1]);
    lemma_has_slot(h, cfg, run, units, n, c, now);
    let e = old.slots[c].q.h3s.conn;
    if !(e.v_phase_spec() is Open) {
        lemma_shut_last(run, n, c, now, chain, paths);
        lemma_shape_shut(h, cfg, run, units, n, c, now);
        lemma_shape_plain(h, cfg, run, units, ls, n, c, now, chain, paths);
        return (whole_of(run, units, n)[led_of(run, units, n).0.who[c]], 0);
    }
    lemma_has_who(h, cfg, run, units, n, c, now);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, n, c);
    let a = led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts;
    let m = a.len() as int;
    assert(crate::tabled_chain::last_open(run, n, c, chain, if y.n <= m { 0 } else { y.n - m })) by {
        assert forall|v: int| (if y.n <= m { 0 } else { y.n - m }) < v <= new.hist.len() - old.hist.len() implies !((#[trigger] chain[v]).h3s.conn.v_phase_spec() is Open) by {}
    }
    if y.n <= m {
        lemma_shape_plain(h, cfg, run, units, ls, n, c, now, chain, paths);
        return (whole_of(run, units, n)[led_of(run, units, n).0.who[c]], 0);
    }
    let g = lemma_shape_woven(h, cfg, run, units, ls, n, c, now, chain, paths, y);
    (g, y.n - m)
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


/// The view's whole list and its plain one are one but for recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_view_strip(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= n <= units.len(),
        led_of(run, units, n).0.who.contains_key(c),
        0 <= led_of(run, units, n).0.who[c] < led_of(run, units, n).0.ls.len(),
    ensures
        strip(whole_of(run, units, n)[led_of(run, units, n).0.who[c]]) == strip(led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts),
{
    hide(server_ok_run);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    reveal(wholes);
}

pub proof fn lemma_take_added(a: Seq<Act>, xs: Seq<Act>, a2: Seq<Act>, k: int)
    requires
        a2 == a + xs,
        0 <= k <= xs.len(),
    ensures
        a2.take(a.len() + k) == a + xs.take(k),
{
    assert(a2.take(a.len() + k) =~= a + xs.take(k));
}

/// Lists one but for recovery's sent the same packets, with the datagrams `zs` after them.
pub proof fn lemma_flights_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, zs: Seq<Act>)
    requires
        strip(b) == strip(a),
    ensures
        flights(h, a + zs) == flights(h, b) + flights(h, zs),
{
    crate::woven::lemma_strip_cat(a, zs);
    crate::woven::lemma_strip_cat(b, zs);
    lemma_flights_strip(h, a + zs);
    lemma_flights_strip(h, b + zs);
    lemma_flights_cat(h, b, zs);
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
    let j = led_of(run, units, n).0.who[c];
    let (a, a2) = (led_of(run, units, n).0.ls[j].acts, led_of(run, units, n + 1).0.ls[j].acts);
    let b = whole_of(run, units, n)[j];
    let xs = chain_acts(run[n], c, now, run[n + 1]);
    lemma_take_added(a, xs, a2, k);
    lemma_split_hist(h, cfg, run, units, n, c, now, k);
    lemma_view_strip(h, cfg, run, units, n, c);
    lemma_flights_same(h, a, b, xs.take(k));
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
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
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
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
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
    // a state still open behind the datagram would have a reason for its close: it has none to give
    if chain[i + 1].h3s.conn.v_phase_spec() is Open {
        lemma_dgram_reasoned(h, cfg, run, units, ls, n, c, now, chain, paths, b, 0, i);
    }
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
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], run[n].slots[c].q)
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
