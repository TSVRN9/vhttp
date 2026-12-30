//! What stands behind each datagram a life sent (`stood`): the server's connection, whose log is what the life had taken by then and whose
//! own record what it had sent, gave those packets by one `transmit_step`, for the path whose address the datagram went to. So each clause of
//! `master::sent_allowed` can be read off quic's and quictls' ensures (docs/areas/cl-actok.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::credit::*;
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::gens::{chain_acts, lemma_chain_is, lemma_clock_rises, lemma_tick_low, lemma_time_is};
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::*;
use crate::outs::*;
use crate::recovered::chain_of;
use crate::sealed::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::datagram::PathId;
use quic::route::ConnId;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::qsg::recs::last_dgram;

verus! {

/// Act `n` of life `j` was done in unit `k`.
#[verifier::opaque]
pub open spec fn done_in(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int, k: int) -> bool {
    let (a, b) = (led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls);
    0 <= k < units.len() && 0 <= j < b.len() && (if j < a.len() { a[j].acts.len() as int } else { 0 }) <= n < b[j].acts.len()
}

/// Each act was done in some unit.
#[verifier::spinoff_prover]
proof fn lemma_done_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int, m: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= n < led_of(run, units, m).0.ls[j].acts.len(),
    ensures
        0 <= k < m,
        done_in(run, units, j, n, k),
    decreases m,
{
    hide(server_ok_run);
    if m == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
        0
    } else {
        let a = led_of(run, units, m - 1).0.ls;
        if j < a.len() && n < a[j].acts.len() {
            lemma_done_upto(h, cfg, run, units, j, n, m - 1)
        } else {
            reveal(done_in);
            m - 1
        }
    }
}

pub proof fn lemma_done_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
    ensures
        done_in(run, units, j, n, k),
{
    hide(server_ok_run);
    reveal(lives_are);
    lemma_done_upto(h, cfg, run, units, j, n, units.len() as int)
}

/// Act `n` of `l`, a datagram, is what the connection `o` gave by a step to `q`, on the path `p` of slot `s`; `o` is where the acts before
/// brought it.
#[verifier::opaque]
pub open spec fn stood(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId) -> bool {
    let a = l.acts.take(n);
    l.acts[n] matches Act::Sent { at, ps, .. } && {
        &&& 0 <= at < h.len() && h[at] is Sent
        &&& s.addrs.contains_key(p) && s.addrs[p] == ev_peer(h[at])
        &&& ev_data(h[at]).len() <= quic::datagram::MAX_DATAGRAM
        &&& transmit_step(o, ev_now(h[at]), q, Some(p), ev_data(h[at]))
        &&& last_dgram(q).packets == ps
        &&& slot_told(h, cfg, Life { acts: a, ..l }, o)
        &&& sents(a) == sent_log(o)
        &&& ev_now(h[at]) == time_of(h, a)
        &&& forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at)
    }
}

/// Where in the run: send `i` of unit `k`, for slot `c`.
#[verifier::opaque]
pub open spec fn sent_in(run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int, n: int, k: int, i: int) -> bool {
    let (old, new, w) = (run[k], run[k + 1], led_of(run, units, k).0);
    0 <= k < units.len() && (units[k] matches Unit::Transmit { slot: c, now } && {
        &&& w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len()
        &&& 0 <= i < new.hist.len() - old.hist.len() && n == w.ls[j].acts.len() + i
        &&& l.acts.take(n) == w.ls[j].acts + chain_acts(old, c, now, new).take(i)
        &&& l.acts[n] == chain_acts(old, c, now, new)[i]
        &&& n < l.acts.len()
    })
}

/// A life at view `k` grew into the one it is in the end.
#[verifier::spinoff_prover]
pub proof fn lemma_grown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        0 <= j < ls.len(),
        life_grows(led_of(run, units, k).0.ls[j], ls[j]),
{
    hide(server_ok_run);
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    reveal(crate::named::later);
}

/// A unit that is no transmit sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_not_quiet(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int, n: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        !(u is Transmit),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        0 <= j < led_next(old, u, new, p, r).0.ls.len(),
        (if j < r.0.ls.len() { r.0.ls[j].acts.len() as int } else { 0 }) <= n < led_next(old, u, new, p, r).0.ls[j].acts.len(),
    ensures
        !(led_next(old, u, new, p, r).0.ls[j].acts[n] is Sent),
{
    hide(unit_ok);
    let w2 = led_next(old, u, new, p, r).0;
    lemma_unit_silent(old, u, new, r.0);
    let b = w2.ls[j].acts;
    let w1 = acts_next(old, u, new, r.0);
    assert(b == w1.ls[j].acts && w2.ls.len() == w1.ls.len()) by {
        reveal(led_next);
    }
    let a = if j < r.0.ls.len() { r.0.ls[j].acts } else { Seq::empty() };
    if j < r.0.ls.len() {
        assert(life_grows(r.0.ls[j], w2.ls[j]));
    }
    assert(sents(a) == sents(b));
    lemma_none_sent(a, b, n);
}

/// A transmit unit's datagrams are of the life its slot leads.
#[verifier::spinoff_prover]
proof fn lemma_whose_sent(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int, n: int)
    requires
        world_ok(old, r.0),
        u is Transmit,
        old.slots.contains_key(u->Transmit_slot),
        0 <= j < led_next(old, u, new, p, r).0.ls.len(),
        (if j < r.0.ls.len() { r.0.ls[j].acts.len() as int } else { 0 }) <= n < led_next(old, u, new, p, r).0.ls[j].acts.len(),
    ensures
        ({
            let c = u->Transmit_slot;
            &&& r.0.who.contains_key(c) && r.0.who[c] == j && j < r.0.ls.len()
            &&& led_next(old, u, new, p, r).0.ls[j].acts == r.0.ls[j].acts + chain_acts(old, c, u->Transmit_now, new)
        }),
{
    let c = u->Transmit_slot;
    crate::lifted::lemma_sent_step(old, u, new, p, r);
    let w2 = led_next(old, u, new, p, r).0;
    assert(r.0.who.dom().contains(c)) by {
        assert(old.slots.dom().contains(c));
    }
    assert(r.0.who.contains_key(c));
    let i = r.0.who[c];
    assert(forall|m: int| 0 <= m < w2.ls.len() && m != i ==> (#[trigger] w2.ls[m]).acts == r.0.ls[m].acts) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, r.0);
        reveal(moved_next);
    }
}

/// A datagram was sent in a transmit unit of the slot that leads its life.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int) -> (x: (int, int))
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
    ensures
        sent_in(run, units, ls[j], j, n, x.0, x.1),
{
    hide(server_ok_run);
    let k = lemma_done_in(h, cfg, run, units, ls, j, n);
    reveal(done_in);
    lemma_led_step(h, cfg, run, units, k);
    lemma_in_unit(h, cfg, run, units, ls, j, n, k)
}

/// `lemma_in_unit` for a transmit, in a query of its own (rlimit).
#[verifier::spinoff_prover]
proof fn lemma_in_sent(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int, k: int)
    requires
        done_in(run, units, j, n, k),
        units[k] is Transmit,
        run[k].slots.contains_key(units[k]->Transmit_slot),
        unit_ok(run[k], units[k], run[k + 1]),
        world_ok(run[k], led_of(run, units, k).0),
        led_of(run, units, k + 1).0.ls[j].acts.is_prefix_of(ls[j].acts),
    ensures
        sent_in(run, units, ls[j], j, n, k, n - led_of(run, units, k).0.ls[j].acts.len()),
{
    let (old, u, new, p, r) = (run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k));
    assert(sent_ok(old, u->Transmit_slot, u->Transmit_now, new));
    reveal(done_in);
    let r2 = led_of(run, units, k + 1);
    assert(r2 == led_next(old, u, new, p, r));
    let b = r2.0.ls[j].acts;
    assert(b[n] == ls[j].acts[n]);
    lemma_whose_sent(old, u, new, p, r, j, n);
    let a = r.0.ls[j].acts;
    let xs = chain_acts(old, u->Transmit_slot, u->Transmit_now, new);
    assert(ls[j].acts.take(n) =~= a + xs.take(n - a.len()));
    assert(sent_in(run, units, ls[j], j, n, k, n - a.len())) by {
        reveal(sent_in);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_in_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int, k: int) -> (x: (int, int))
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        done_in(run, units, j, n, k),
        ls[j].acts[n] is Sent,
        unit_ok(run[k], units[k], run[k + 1]),
        world_ok(run[k], led_of(run, units, k).0),
        grows(led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls),
    ensures
        sent_in(run, units, ls[j], j, n, x.0, x.1),
{
    hide(server_ok_run);
    let (old, u, new, p, r) = (run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k));
    assert(u matches Unit::Transmit { slot, now } ==> sent_ok(old, slot, now, new));
    assert(u matches Unit::Transmit { slot, now } ==> old.slots.contains_key(slot));
    reveal(done_in);
    let r2 = led_of(run, units, k + 1);
    assert(r2 == led_next(old, u, new, p, r));
    let b = r2.0.ls[j].acts;
    assert(b.is_prefix_of(ls[j].acts)) by {
        lemma_grown(h, cfg, run, units, ls, k + 1, j);
    }
    assert(b[n] == ls[j].acts[n]);
    if !(u is Transmit) {
        lemma_not_quiet(old, u, new, p, r, j, n);
        (0, 0)
    } else {
        lemma_in_sent(run, units, ls, j, n, k);
        (k, n - led_of(run, units, k).0.ls[j].acts.len())
    }
}

/// The time of the acts of a life not over is that of whatever comes before the next clock read.
#[verifier::spinoff_prover]
proof fn lemma_time_now(h0: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int)
    requires
        one_clock(h),
        h0.is_prefix_of(h),
        ticks_ok(h0, l),
        !over(l),
        all_came(h0, cfg, l),
        l.acts.is_prefix_of(b),
        forall|i: int| l.acts.len() <= i < b.len() ==> !(#[trigger] b[i] is Tick),
        h0.len() <= at < h.len() && h[at] is Sent,
        forall|i: int| h0.len() <= i <= at ==> !(#[trigger] h[i] is Clock),
    ensures
        ev_now(h[at]) == time_of(h, b),
{
    let a = l.acts;
    let z = born(l);
    assert forall|i: int| 0 <= i < h0.len() implies h0[i] == #[trigger] h[i] by {
        assert(h.take(h0.len() as int)[i] == h[i]);
    }
    assert(h0[z] is Recv) by {
        reveal(all_came);
        assert(came(h0, cfg, l, a.take(0), a[0]));
    }
    assert(b[0] == a[0]) by {
        assert(b.take(a.len() as int)[0] == b[0]);
    }
    lemma_no_ticks(a, b);
    lemma_time_is(h, b);
    lemma_tick_last(a);
    assert(clock_ok(h, at));
    assert(clock_ok(h, z));
    lemma_tick_low(h, at);
    lemma_tick_low(h, z);
    let c = tick_of(h, at);
    assert(h[c] is Clock && c < h0.len());
    if let Some(t) = last_tick(a) {
        let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (Act::Tick { at: t }) && forall|m: int| k < m < a.len() ==> !(
        #[trigger] a[m] is Tick);
        assert(h0[t] is Clock);
        assert(t <= c) by {
            lemma_last_clock(h, t, at);
        }
        if t < c {
            assert(h0[c] is Clock);
            assert(ticked(l, c));
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: c });
            assert(i <= k);
            assert(false);
        }
    } else {
        if c > z {
            assert(h0[c] is Clock);
            assert(ticked(l, c));
            assert(false);
        }
        lemma_no_clock(h, z, at);
    }
}

/// `tick_of` is the last clock read.
proof fn lemma_last_clock(h: Seq<Ev>, t: int, at: int)
    requires
        0 <= t <= at,
        h[t] is Clock,
    ensures
        t <= tick_of(h, at),
    decreases at,
{
    if t < at && !(h[at] is Clock) {
        lemma_last_clock(h, t, at - 1);
    }
}

/// None between: the same one.
proof fn lemma_no_clock(h: Seq<Ev>, z: int, at: int)
    requires
        0 <= z <= at,
        tick_of(h, at) <= z,
    ensures
        tick_of(h, z) == tick_of(h, at),
    decreases at,
{
    if z < at {
        assert(!(h[at] is Clock));
        lemma_no_clock(h, z, at - 1);
    }
}

/// A chain's datagrams, as acts.
#[verifier::spinoff_prover]
proof fn lemma_chain_sents(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        sents(a) == sent_log(old.slots[c].q),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        sents(a + chain_acts(old, c, now, new).take(m)) == sent_log(chain[m]),
    decreases m,
{
    let xs = chain_acts(old, c, now, new);
    if m == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        lemma_chain_sents(old, c, now, new, chain, paths, a, m - 1);
        lemma_chain_dgram(old, c, now, new, chain, paths, m - 1);
        let n = old.hist.len() as int;
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m - 1));
        quictls::qsg::sends::lemma_sent_transmit(chain[m - 1], now, chain[m], Some(paths[m - 1]), ev_data(new.hist[n + m - 1]));
        let (b, d) = (chain[m - 1].h3s.conn.v_out_log(), chain[m].h3s.conn.v_out_log());
        let y = a + xs.take(m);
        assert(y.drop_last() =~= a + xs.take(m - 1));
        assert(y.last() == xs[m - 1]);
        assert(d == b.push(d.last()));
        assert(sent_log(chain[m]) =~= sent_log(chain[m - 1]).push(d.last().packets));
    }
}

/// Every act of a life of the view with history `h0` rests on what `h0` holds.
#[verifier::spinoff_prover]
proof fn lemma_acts_before(h0: Seq<Ev>, chains: Seq<tls::config::SpecCertChain>, l: Life, log: Seq<quictls::glue::TlsCall>, owner: Map<int, int>, j: int, at: int)
    requires
        told_by(h0, chains, l, log),
        ticks_ok(h0, l),
        owns(h0, owner, l, j),
        h0.len() <= at,
    ensures
        forall|i: int| 0 <= i < l.acts.len() ==> before(#[trigger] l.acts[i], at),
{
    reveal(told_by);
    reveal(acts_in);
    assert forall|i: int| 0 <= i < l.acts.len() implies before(#[trigger] l.acts[i], at) by {
        match l.acts[i] {
            Act::Opened { at: b, .. } => assert(takes(l.acts[i], b)),
            Act::Refused { at: b, .. } => assert(takes(l.acts[i], b)),
            Act::Reset { at: b } => assert(takes(l.acts[i], b)),
            Act::Sent { at: b, .. } => assert(takes(l.acts[i], b)),
            _ => {},
        }
    }
}

/// What the view `old` knows of the life `l0` that its slot `c` leads, `j`.
#[verifier::opaque]
pub open spec fn led_there(old: SpecServer, cfg: SpecConfig, c: ConnId, l0: Life, owner: Map<int, int>, j: int) -> bool {
    &&& slot_told(old.hist, cfg, l0, old.slots[c].q)
    &&& ticks_ok(old.hist, l0) && !over(l0)
    &&& owns(old.hist, owner, l0, j)
    &&& all_came(old.hist, cfg, l0)
    &&& sents(l0.acts) == sent_log(old.slots[c].q)
}

#[verifier::spinoff_prover]
pub proof fn lemma_led_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            led_there(run[k], cfg, c, w.ls[w.who[c]], w.owner, w.who[c]) && 0 <= w.who[c] < w.ls.len()
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_led_heard(h, cfg, run, units, k);
    crate::why_run::lemma_run_led(h, cfg, run, units, k);
    assert(run[k].cfg == cfg) by {
        reveal(server_ok_run);
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    }
    let l0 = w.ls[w.who[c]];
    assert(slot_told(run[k].hist, cfg, l0, run[k].slots[c].q) && all_came(run[k].hist, cfg, l0)) by {
        reveal(heard_ok);
        assert(life_told(run[k].hist, cfg, w.ls[w.who[c]]));
    }
    reveal(led_there);
}

/// The history of the views about unit `k`.
proof fn lemma_hists(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        run[k].hist.is_prefix_of(run[k + 1].hist),
        run[k + 1].hist.is_prefix_of(h),
        run[k].hist.is_prefix_of(h),
        units[k] matches Unit::Transmit { slot, now } ==> sent_ok(run[k], slot, now, run[k + 1]),
{
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k + 1);
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(run[k + 1].hist.take(run[k].hist.len() as int) == run[k].hist);
}

/// Send `i` of a transmit unit from the view `old`, whose life of slot `c` is `l0`.
#[verifier::spinoff_prover]
proof fn lemma_stood_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, c: ConnId, now: u64, new: SpecServer, l0: Life, owner: Map<int, int>, j: int, l: Life, n: int, i: int) -> (
    x: (SpecQuicServer, SpecQuicServer, PathId))
    requires
        one_clock(h),
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(h),
        led_there(old, cfg, c, l0, owner, j),
        l0.tp == l.tp && l0.odcid == l.odcid,
        0 <= i < new.hist.len() - old.hist.len(),
        l.acts.take(n) == l0.acts + chain_acts(old, c, now, new).take(i),
        l.acts[n] == chain_acts(old, c, now, new)[i],
        0 <= n < l.acts.len(),
    ensures
        stood(h, cfg, l, n, old.slots[c], x.0, x.1, x.2),
        x.0 == chain_of(old, c, now, new).0[i],
        x.1 == chain_of(old, c, now, new).0[i + 1],
        x.2 == chain_of(old, c, now, new).1[i],
{
    reveal(led_there);
    let n0 = old.hist.len() as int;
    let at = n0 + i;
    let xs = chain_acts(old, c, now, new);
    let a = l.acts.take(n);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_chain_sents(old, c, now, new, chain, paths, l0.acts, i);
    lemma_chain_dgram(old, c, now, new, chain, paths, i);
    lemma_acts_before(old.hist, cfg.chains, l0, old.slots[c].q.log, owner, j, at);
    assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, i));
    assert forall|m: int| 0 <= m < new.hist.len() implies #[trigger] h[m] == new.hist[m] by {
        assert(h.take(new.hist.len() as int)[m] == h[m]);
    }
    assert(l0.acts =~= a.take(l0.acts.len() as int));
    lemma_told_idle(old.hist, h, cfg.chains, l0, Life { acts: a, ..l }, old.slots[c].q.log);
    assert forall|m: int| n0 <= m <= at implies !(#[trigger] h[m] is Clock) by {
        assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, m - n0));
    }
    lemma_time_now(old.hist, h, cfg, l0, a, at);
    assert forall|m: int| 0 <= m < a.len() implies before(#[trigger] a[m], at) by {
        if m < l0.acts.len() {
            assert(a[m] == l0.acts[m]);
        } else {
            assert(a[m] == xs[m - l0.acts.len()]);
        }
    }
    assert(stood(h, cfg, l, n, old.slots[c], chain[i], chain[i + 1], paths[i])) by {
        reveal(stood);
    }
    (chain[i], chain[i + 1], paths[i])
}

/// Every datagram that a life sent stood so.
#[verifier::spinoff_prover]
pub proof fn lemma_stood(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int) -> (x: (SpecSlot, SpecQuicServer, SpecQuicServer, PathId))
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
    ensures
        stood(h, cfg, ls[j], n, x.0, x.1, x.2, x.3),
{
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    lemma_stood_at(h, cfg, run, units, ls, j, n, k, i)
}

/// And in that unit.
#[verifier::spinoff_prover]
pub proof fn lemma_stood_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int, k: int, i: int) -> (x: (SpecSlot, SpecQuicServer, SpecQuicServer, PathId))
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        sent_in(run, units, ls[j], j, n, k, i),
    ensures
        stood(h, cfg, ls[j], n, x.0, x.1, x.2, x.3),
        ({
            let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
            let y = chain_of(run[k], c, now, run[k + 1]);
            x == (run[k].slots[c], y.0[i], y.0[i + 1], y.1[i])
        }),
{
    reveal(sent_in);
    let (old, new, w) = (run[k], run[k + 1], led_of(run, units, k).0);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    lemma_hists(h, cfg, run, units, k);
    lemma_led_there(h, cfg, run, units, k, c);
    let l0 = w.ls[j];
    lemma_grown(h, cfg, run, units, ls, k, j);
    let x = lemma_stood_unit(h, cfg, old, c, now, new, l0, w.owner, j, ls[j], n, i);
    (old.slots[c], x.0, x.1, x.2)
}

} // verus!
