//! The joint induction over the table's paths: at every view of a run, every open connection's table is told by its acts
//! (`met_table::table_told`). One view on from the one before, by the kind of unit: a new connection (`met_born`), its own
//! transmit, another's, a timer of its own, a datagram or a backlog's unit that moved it, and any unit that left its paths.
use vstd::prelude::*;

use crate::chal_answered::tables_wf;
use crate::chal_dgram::acts_of;
use crate::chal_went::sendish;
use crate::exact::*;
use crate::gone_paths::open_one;
use crate::lives::*;
use crate::master::*;
use crate::met_paths::met_told;
use crate::met_table::{fed_clocks, fed_new, fed_old, ran, table_told};
use crate::pathed::*;
use crate::roads::open_slot;
use crate::strip::{is_rec, strip};
use crate::theorem::*;
use crate::woven::*;
use crate::ConnId;
use quic::h3s_event::AppEvent;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_fed::{conn_fed, trs_lawful};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::path_heard::{paths_step, PathWhy};
use quic::datagram::PathId;
use quic::path::Paths;
use quic::route::SpecRoute;
use quictls::api_spec::qs_step::timeout_step;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// `trs_lawful`, kept from the solver: its quantifiers are of no use to the dispatch.
#[verifier::opaque]
pub open spec fn lawful_at(c: SpecConn) -> bool {
    trs_lawful(c)
}

/// What a view says of slot `c`.
pub open spec fn told_view(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& table_told(h, acts_of(run, units, k, c, k), run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs)
    &&& lawful_at(run[k].slots[c].q.h3s.conn)
}

/// Acts after `a` that send nothing and forget nothing keep a path.
proof fn lemma_met_grown(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, y: quic::path::SpecPath, x: Addr)
    requires
        met_told(h, a, y, x),
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
    ensures
        met_told(h, b, y, x),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(a.is_prefix_of(d)) by {
            assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(crate::amps::no_drop(d)) by {
            assert forall|k: int| 0 <= k < d.len() implies !((#[trigger] d[k]) is Dropped) by {
                assert(d[k] == b[k]);
            }
        }
        assert forall|k: int| a.len() <= k < d.len() implies !((#[trigger] d[k]) is Sent) by {
            assert(d[k] == b[k]);
        }
        lemma_met_grown(h, a, d, y, x);
        let s = b.last();
        assert(!(b[b.len() - 1] is Sent) && !(b[b.len() - 1] is Dropped));
        crate::met_sends::lemma_met_other(h, d, s, y, x);
        assert(d.push(s) =~= b);
    }
}

/// ... and a table: of the same histories, at the same addresses.
pub proof fn lemma_table_grown(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, p: Paths, m: Map<PathId, Addr>)
    requires
        table_told(h, a, p, m),
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
    ensures
        table_told(h, b, p, m),
{
    reveal(table_told);
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies met_told(h, b, p.path(q), m[q]) by {
        lemma_met_grown(h, a, b, p.path(q), m[q]);
    }
    assert(crate::met_table::sends_home(h, b, m)) by {
        assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Sent implies m.contains_value(ev_peer(h[b[n]->Sent_at])) by {
            assert(n < a.len());
            assert(b.take(a.len() as int) == a);
            assert(a[n] == b[n]);
        }
    }
}

/// A connection open at a view has acts there: its life's first act is no step of loss recovery.
#[verifier::spinoff_prover]
pub proof fn lemma_acts_some(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
    ensures
        acts_of(run, units, k, c, k).len() > 0,
{
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let fs = whole_of(run, units, k);
    assert(0 <= j < w.ls.len() && w.ls[j].acts.len() > 0 && (w.ls[j].acts[0] is Opened || w.ls[j].acts[0] is Refused)) by {
        reveal(world_ok);
        assert(ticks_ok(run[k].hist, w.ls[j]));
    }
    assert(strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    let i = crate::met_born::lemma_in_strip(w.ls[j].acts, 0);
    let n = crate::met_born::lemma_of_strip(fs[j], i);
    reveal(acts_of);
}

/// The slot's table is of the paths at its addresses, and none has left it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_keys(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        crate::slot_paths::addrs_apart(run[k].slots[c].addrs),
        forall|q: PathId| #[trigger] run[k].slots[c].q.h3s.conn.paths.paths.has(q) <==> run[k].slots[c].addrs.contains_key(q),
        forall|q: PathId| #[trigger] run[k].slots[c].q.h3s.conn.paths.paths.ever(q) ==> run[k].slots[c].q.h3s.conn.paths.paths.has(q),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_len(h, cfg, run, units);
    crate::paths_agree::lemma_view_keys(h, cfg, run, units, k, c);
    crate::kept_paths::lemma_paths_kept(h, cfg, run, units, k);
    reveal(crate::kept_paths::paths_kept);
}

/// A unit that moved `c` finds the server's clock where it left it.
#[verifier::spinoff_prover]
proof fn lemma_clocks(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
        unit_ok(run[k], units[k], run[k + 1]),
        !(units[k] is Observe),
    ensures
        run[k].last_now < u64::MAX,
        run[k + 1].slots[c].q.h3s.conn.now <= run[k].last_now,
{
    hide(server_ok_run);
    let (old, new) = (run[k], run[k + 1]);
    crate::chal_live_run::lemma_len(h, cfg, run, units);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, k);
    crate::home_rtt::lemma_quiet_now(old, units[k], new);
    crate::home_pto::lemma_view_in(h, cfg, run, units, k + 1);
    let w = led_of(run, units, k + 1).0;
    assert(w.who.contains_key(c));
    assert(new.slots[c].q.h3s.conn.now <= new.last_now) by {
        reveal(crate::recs::conn_rec);
    }
}

/// The addresses only grew.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_addrs_grew(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
    ensures
        crate::recs::addrs_grew(run[k].slots[c].addrs, run[k + 1].slots[c].addrs),
{
    hide(server_ok_run);
    hide(run_ok);
    crate::chal_still::lemma_fed_so(h, cfg, run, units, k, c);
}

/// Both tables of the unit are well formed.
proof fn lemma_both_wf(a: SpecConn, b: SpecConn)
    requires
        lawful_at(a),
        lawful_at(b),
    ensures
        tables_wf(a.paths.paths, b.paths.paths),
        b.paths.paths.wf(),
{
    reveal(lawful_at);
    reveal(crate::chal_answered::tables_wf);
    crate::chal_live_run::lemma_lawful_wf(a);
    crate::chal_live_run::lemma_lawful_wf(b);
}

#[verifier::spinoff_prover]
proof fn lemma_fed_clocks(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        unit_ok(run[k], units[k], run[k + 1]),
        !(units[k] is Observe),
        lawful_at(run[k].slots[c].q.h3s.conn),
        lawful_at(run[k + 1].slots[c].q.h3s.conn),
    ensures
        fed_clocks(run, k, c),
{
    hide(led_of);
    hide(server_ok_run);
    hide(run_ok);
    hide(unit_ok);
    crate::chal_live_run::lemma_len(h, cfg, run, units);
    lemma_clocks(h, cfg, run, units, k, c);
    lemma_both_wf(run[k].slots[c].q.h3s.conn, run[k + 1].slots[c].q.h3s.conn);
    reveal(fed_clocks);
}

#[verifier::spinoff_prover]
proof fn lemma_fed_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        unit_ok(run[k], units[k], run[k + 1]),
        !(units[k] is Observe),
        lawful_at(run[k].slots[c].q.h3s.conn),
        lawful_at(run[k + 1].slots[c].q.h3s.conn),
    ensures
        fed_new(run, k, c),
{
    hide(led_of);
    hide(server_ok_run);
    hide(run_ok);
    hide(unit_ok);
    crate::chal_live_run::lemma_len(h, cfg, run, units);
    lemma_keys(h, cfg, run, units, k + 1, c);
    reveal(fed_new);
}

#[verifier::spinoff_prover]
proof fn lemma_fed_old(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        unit_ok(run[k], units[k], run[k + 1]),
        !(units[k] is Observe),
        lawful_at(run[k].slots[c].q.h3s.conn),
        lawful_at(run[k + 1].slots[c].q.h3s.conn),
    ensures
        fed_old(run, k, c),
{
    hide(led_of);
    hide(server_ok_run);
    hide(run_ok);
    hide(unit_ok);
    crate::chal_live_run::lemma_len(h, cfg, run, units);
    lemma_keys(h, cfg, run, units, k, c);
    lemma_addrs_grew(h, cfg, run, units, k, c);
    reveal(fed_old);
}

/// The three of them, over `ran`.
#[verifier::spinoff_prover]
proof fn lemma_fed_ran(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        ran(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        !(units[k] is Observe),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        lawful_at(run[k].slots[c].q.h3s.conn),
        lawful_at(run[k + 1].slots[c].q.h3s.conn),
    ensures
        fed_clocks(run, k, c),
        fed_new(run, k, c),
        fed_old(run, k, c),
{
    hide(led_of);
    hide(server_ok_run);
    hide(run_ok);
    hide(unit_ok);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(ran);
    }
    crate::chal_live_run::lemma_unit_is(h, cfg, run, units, k);
    lemma_fed_clocks(h, cfg, run, units, k, c);
    lemma_fed_new(h, cfg, run, units, k, c);
    lemma_fed_old(h, cfg, run, units, k, c);
}

/// A datagram or a backlog's unit that moved `c` (`met_table::lemma_table_fed`).
#[verifier::spinoff_prover]
proof fn lemma_run_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        ran(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        open_slot(run[k + 1], c),
        crate::wake::timers_run(run[k], c, run[k].last_now),
        !(units[k] is Observe),
        told_view(h, run, units, k, c),
        lawful_at(run[k + 1].slots[c].q.h3s.conn),
    ensures
        table_told(h, acts_of(run, units, k + 1, c, k + 1), run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    hide(led_of);
    hide(crate::wake::timers_run);
    lemma_fed_ran(h, cfg, run, units, k, c);
    crate::met_table::lemma_table_fed(h, cfg, run, units, k, c);
}

/// A new connection's (`met_born::lemma_table_born`).
#[verifier::spinoff_prover]
proof fn lemma_run_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
    ensures
        told_view(h, run, units, k + 1, c),
{
    hide(server_ok_run);
    assert(lawful_at(run[k + 1].slots[c].q.h3s.conn)) by {
        crate::chal_live_run::lemma_born_lawful(h, cfg, run, units, k, c);
        reveal(lawful_at);
    }
    crate::chal_live_run::lemma_len(h, cfg, run, units);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    assert(run[k + 1].slots.contains_key(c) && !run[k].slots.contains_key(c)) by {
        reveal(world_ok);
        assert(g.who.dom().contains(c));
        assert(!w.who.dom().contains(c));
    }
    crate::met_born::lemma_table_born(h, cfg, run, units, k, c);
}

/// What a transmit of `c`'s leaves its life with: `woven`, with no act of the road's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_woven(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>) -> (xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k + 1, c),
        sends_chain(run[k], c, now, run[k + 1], chain, paths),
    ensures
        ({
            let (old, new) = (run[k], run[k + 1]);
            &&& new.hist.is_prefix_of(h) && old.hist.len() <= new.hist.len()
            &&& new.slots[c].addrs == old.slots[c].addrs
            &&& xs.len() == new.hist.len() - old.hist.len()
            &&& forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
                == chain[v + 1].h3s.conn.v_out_log().last().packets
            &&& acts_of(run, units, k + 1, c, k + 1) == woven(new.slots[c].q.h3s.conn.ld, old.slots[c].addrs, true,
                old.slots[c].q.h3s.conn.ld.steps.len() as int, acts_of(run, units, k, c, k), xs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = crate::chal_run::lemma_sent_led(h, cfg, run, units, k, c, now);
    let w2 = acts_next(old, u, new, w);
    crate::chal_run::lemma_sent_parts(h, old, c, now, new, w, w2, chain, paths, j);
    assert(new.slots[c].addrs == old.slots[c].addrs);
    let fs = whole_of(run, units, k);
    let xs = g.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_acts_some(h, cfg, run, units, k, c);
    assert(acts_of(run, units, k, c, k) == fs[j]) by {
        reveal(acts_of);
    }
    let (b, r) = (fs[j], new.slots[c].q.h3s.conn.ld);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let a = woven(r, new.slots[c].addrs, true, o, b, xs);
    let f = whole_next(old, u, new, w, g, fs)[j];
    assert(f == a) by {
        crate::home_rtt::lemma_next_pathed(h, old, u, new, w, g, fs, c);
        if on_road(old, new, c) {
            lemma_no_road(h, old, c, now, new, chain, paths, xs, a, b);
        }
    }
    assert(whole_of(run, units, k + 1) == whole_next(old, u, new, w, g, fs));
    assert(acts_of(run, units, k + 1, c, k + 1) == f) by {
        reveal(acts_of);
    }
    xs
}

/// A transmit opened nothing, so no act says where the connection went.
#[verifier::spinoff_prover]
proof fn lemma_no_road(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>,
    xs: Seq<Act>, a: Seq<Act>, b: Seq<Act>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.is_prefix_of(h),
        old.hist.len() <= new.hist.len(),
        b.len() > 0,
        xs.len() == new.hist.len() - old.hist.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
            == chain[v + 1].h3s.conn.v_out_log().last().packets,
        a == woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs),
    ensures
        pathed(new.hist, a, b.len() as int, road(old, c), road(new, c)) == a,
{
    let (r, o) = (new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
    crate::chal_unit::lemma_unit_sent(h, old, c, now, new, chain, paths, xs);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now) by {
        assert(sent_at(h, old.hist.len() as int, old.slots[c], now, paths, chain, v));
    }
    lemma_woven_sendish(h, r, new.slots[c].addrs, o, b, xs, now);
    lemma_last_opened(a, b.len() as int);
    assert(last_opened(a, b.len() as int) == 0) by {
        if last_opened(a, b.len() as int) != 0 {
            assert(sendish(h, a[last_opened(a, b.len() as int) - 1], now));
        }
    }
    reveal(pathed);
}

/// All that a transmit puts after `b` is its sends and recovery's steps.
pub(crate) proof fn lemma_woven_sendish(h: Seq<Ev>, r: quic::api_spec::ld_run::LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, now: u64)
    requires
        b.len() > 0,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now),
    ensures
        crate::chal_went::went(h, b, woven(r, m, true, o, b, xs), now),
{
    let n = xs.len() as int;
    crate::chal_unit::lemma_went_weave(h, r, m, o, b, xs, n, now);
    let a = weave(r, m, true, o, b, xs, n);
    let s = stop(r, true, o, xs, n);
    let ys = run_acts(r, m, s, r.steps.len() as int);
    crate::chal_went::lemma_run_sendish(h, r, m, s, r.steps.len() as int, now);
    crate::chal_went::lemma_went_add(h, b, a, ys, now);
}

/// Its own transmit (`met_table::lemma_table_sent`).
#[verifier::spinoff_prover]
proof fn lemma_run_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        told_view(h, run, units, k, c),
    ensures
        table_told(h, acts_of(run, units, k + 1, c, k + 1), run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let (old, new) = (run[k], run[k + 1]);
    crate::chal_run::lemma_sent_led(h, cfg, run, units, k, c, now);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let xs = lemma_sent_woven(h, cfg, run, units, k, c, now, chain, paths);
    lemma_acts_some(h, cfg, run, units, k, c);
    crate::met_table::lemma_table_sent(h, acts_of(run, units, k, c, k), old, c, now, new, chain, paths, xs, new.slots[c].q.h3s.conn.ld,
        old.slots[c].q.h3s.conn.ld.steps.len() as int);
}

/// Another's transmit leaves the slot and its acts.
#[verifier::spinoff_prover]
proof fn lemma_run_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, e: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: e, now }),
        e != c,
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        told_view(h, run, units, k, c),
    ensures
        table_told(h, acts_of(run, units, k + 1, c, k + 1), run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_else_same(h, cfg, run, units, k, c, e, now);
    assert(acts_of(run, units, k + 1, c, k + 1) == acts_of(run, units, k, c, k)) by {
        reveal(acts_of);
    }
}

/// A timer of its own (`met_table::lemma_table_timer`), after the acts it wrote.
#[verifier::spinoff_prover]
proof fn lemma_run_timer(old: SpecServer, u: Unit, new: SpecServer, h: Seq<Ev>, a: Seq<Act>, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        table_told(h, a, old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs),
        new.slots[c].q.h3s.conn.paths.paths.wf(),
        forall|q: PathId| #[trigger] new.slots[c].q.h3s.conn.paths.paths.has(q) <==> new.slots[c].addrs.contains_key(q),
    ensures
        table_told(h, a, new.slots[c].q.h3s.conn.paths.paths, new.slots[c].addrs),
{
    reveal(table_told);
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev)
            && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
    let (p, m) = (old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs);
    let p2 = new.slots[c].q.h3s.conn.paths.paths;
    if e == c {
        let (x, y) = (old.slots[c].q, new.slots[c].q);
        reveal(timeout_step);
        reveal(quic::api_spec::h3s_compose::h3s_step_on_timeout);
        let mid = choose|mid: quic::api_spec::h3s_view::SpecH3Server| #[trigger] quic::api_spec::conn_step::conn_step_on_timeout(x.h3s.conn,
            mid.conn, now, rnd.conn) && quic::api_spec::h3s_compose::h3s_conn_only(x.h3s, mid) && quic::api_spec::h3s_compose::h3s_step_pump(mid,
            y.h3s, Seq::empty(), ev);
        assert(quic::api_spec::conn_paths::conn_paths_timed(x.h3s.conn, mid.conn));
        assert(y.h3s.conn.paths == mid.conn.paths) by {
            reveal(quic::api_spec::h3s_compose::h3s_step_pump);
        }
        assert forall|q: PathId| #[trigger] p2.has(q) == p.has(q) by {
            assert(new.slots[c].addrs == m);
            assert(p.has(q) <==> m.contains_key(q));
        }
        crate::met_table::lemma_table_timer(h, a, Seq::empty(), p, p2, m, x.h3s.conn.v_pto_spec(), mid.conn.now, Seq::empty(), now);
        assert(a + Seq::<Act>::empty() =~= a);
    } else {
        assert(new.slots[c] == old.slots[c]);
    }
}

/// A unit that left `c`'s paths as they were: the acts it wrote send nothing.
#[verifier::spinoff_prover]
proof fn lemma_run_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k], c),
        run[k + 1].slots[c].q.h3s.conn.paths.paths == run[k].slots[c].q.h3s.conn.paths.paths,
        table_told(h, acts_of(run, units, k + 1, c, k + 1), run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs),
    ensures
        table_told(h, acts_of(run, units, k + 1, c, k + 1), run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    let (m, m2) = (run[k].slots[c].addrs, run[k + 1].slots[c].addrs);
    lemma_keys(h, cfg, run, units, k, c);
    lemma_keys(h, cfg, run, units, k + 1, c);
    crate::chal_still::lemma_fed_so(h, cfg, run, units, k, c);
    assert(m2 =~= m) by {
        let p = run[k].slots[c].q.h3s.conn.paths.paths;
        assert forall|q: PathId| #[trigger] m2.contains_key(q) == m.contains_key(q) by {
            assert(p.has(q) <==> m.contains_key(q));
            assert(p.has(q) <==> m2.contains_key(q));
        }
        assert forall|q: PathId| #[trigger] m2.contains_key(q) implies m2[q] == m[q] by {
            assert(m.contains_key(q));
        }
    }
}

/// A unit that is no transmit, of a connection open before it and after.
#[verifier::spinoff_prover]
proof fn lemma_run_fed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        told_view(h, run, units, k, c),
        lawful_at(run[k + 1].slots[c].q.h3s.conn),
    ensures
        table_told(h, acts_of(run, units, k + 1, c, k + 1), run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    crate::chal_live_run::lemma_both(h, cfg, run, units, k, c);
    crate::chal_live_run::lemma_unit_is(h, cfg, run, units, k);
    let (a, b) = (acts_of(run, units, k, c, k), acts_of(run, units, k, c, k + 1));
    assert(acts_of(run, units, k + 1, c, k + 1) == b) by {
        reveal(acts_of);
    }
    crate::met_units::lemma_unit_sends(h, cfg, run, units, k, c);
    let (p, m) = (old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs);
    lemma_table_grown(h, a, b, p, m);
    if u is Timer {
        lemma_keys(h, cfg, run, units, k + 1, c);
        assert(new.slots[c].q.h3s.conn.paths.paths.wf()) by {
            reveal(lawful_at);
            crate::chal_live_run::lemma_lawful_wf(new.slots[c].q.h3s.conn);
        }
        lemma_run_timer(old, u, new, h, b, c);
    } else if u is Pump {
        if new.slots[c] != old.slots[c] {
            crate::chal_still::lemma_served_pump(h, cfg, run, units, k, c);
            assert(ran(h, cfg, run, units)) by {
                reveal(ran);
            }
            lemma_run_moved(h, cfg, run, units, k, c);
        }
    } else if u is Datagram {
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        if exists|e: ConnId| route_spec(old.route, d) == SpecRoute::Existing(e) && old.slots.contains_key(e) && #[trigger] delivered(old, e, d, from,
            now, rnd, new) {
            let e = choose|e: ConnId| route_spec(old.route, d) == SpecRoute::Existing(e) && old.slots.contains_key(e) && #[trigger] delivered(old, e, d,
                from, now, rnd, new);
            if e == c {
                crate::chal_still::lemma_served_datagram(h, cfg, run, units, k, c, d, from, now, rnd);
                assert(ran(h, cfg, run, units)) by {
                    reveal(ran);
                }
                lemma_run_moved(h, cfg, run, units, k, c);
            } else {
                crate::chal_live_run::lemma_delivered_else(old, u, new, e, c);
                lemma_run_kept(h, cfg, run, units, k, c);
            }
        } else {
            crate::chal_live_run::lemma_paths_kept(old, u, new, c);
            lemma_run_kept(h, cfg, run, units, k, c);
        }
    } else {
        crate::chal_live_run::lemma_paths_kept(old, u, new, c);
        lemma_run_kept(h, cfg, run, units, k, c);
    }
}

/// One view on, of a connection open there.
#[verifier::spinoff_prover]
proof fn lemma_run_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
        open_one(run, units, k, c) ==> told_view(h, run, units, k, c),
        led_of(run, units, k).0.who.contains_key(c) ==> open_one(run, units, k, c),
    ensures
        told_view(h, run, units, k + 1, c),
{
    hide(server_ok_run);
    if !led_of(run, units, k).0.who.contains_key(c) {
        lemma_run_born(h, cfg, run, units, k, c);
    } else {
        crate::chal_live_run::lemma_both(h, cfg, run, units, k, c);
        assert(lawful_at(run[k + 1].slots[c].q.h3s.conn)) by {
            reveal(lawful_at);
            crate::chal_live_run::lemma_lawful_step(h, cfg, run, units, k, c);
        }
        if units[k] is Transmit {
            let (e, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
            if e == c {
                lemma_run_sent(h, cfg, run, units, k, c, now);
            } else {
                lemma_run_else(h, cfg, run, units, k, c, e, now);
            }
        } else {
            lemma_run_fed(h, cfg, run, units, k, c);
        }
    }
}

/// `lemma_run_step` over `ran`.
#[verifier::spinoff_prover]
proof fn lemma_step_ran(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        ran(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
        open_one(run, units, k, c) ==> told_view(h, run, units, k, c),
        led_of(run, units, k).0.who.contains_key(c) ==> open_one(run, units, k, c),
    ensures
        told_view(h, run, units, k + 1, c),
{
    reveal(ran);
    lemma_run_step(h, cfg, run, units, k, c);
}

/// `chal_live_run::lemma_was` over `ran`.
#[verifier::spinoff_prover]
proof fn lemma_was_ran(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        ran(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
    ensures
        open_one(run, units, k, c),
{
    reveal(ran);
    crate::chal_live_run::lemma_was(h, cfg, run, units, k, c);
}

proof fn lemma_upto_ran(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        ran(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|c: ConnId| #[trigger] open_one(run, units, k, c) ==> told_view(h, run, units, k, c),
    decreases k,
{
    hide(told_view);
    if k == 0 {
        assert(forall|c: ConnId| !#[trigger] open_one(run, units, k, c)) by {
            reveal_with_fuel(led_of, 1);
        }
    } else {
        let i = k - 1;
        lemma_upto_ran(h, cfg, run, units, i);
        assert forall|c: ConnId| #[trigger] open_one(run, units, k, c) implies told_view(h, run, units, k, c) by {
            if led_of(run, units, i).0.who.contains_key(c) {
                lemma_was_ran(h, cfg, run, units, i, c);
            }
            lemma_step_ran(h, cfg, run, units, i, c);
        }
    }
}

/// At every view of a run, every open connection's table is told by its acts.
pub proof fn lemma_table_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|c: ConnId| #[trigger] open_one(run, units, k, c) ==> told_view(h, run, units, k, c),

{
    assert(ran(h, cfg, run, units)) by {
        reveal(ran);
    }
    lemma_upto_ran(h, cfg, run, units, k);
}

} // verus!
