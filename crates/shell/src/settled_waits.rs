//! `met_waits_table::waits_table` one view on, by the kind of unit (`settled_run`'s step): a unit that is no transmit of the
//! connection adds no challenge to any of its paths; its own transmit places each with its act (`lemma_waits_transmit`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_dgram::acts_of;
use crate::chal_live_run::lives_at;
use crate::chal_run::{chals_at, sends_settled_at};
use crate::chal_unit::{all_sent, starts};
use crate::chal_went::settled_on;
use crate::met_table::table_told;
use crate::slot_paths::addrs_apart;
use crate::exact::*;
use crate::gone_paths::{open_one, rtts_at};
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::met_views::told_view;
use crate::met_waits::waits_placed;
use crate::met_waits_table::{quiet_path, waits_table};
use crate::road_upto::road_view;
use crate::roads::open_slot;
use crate::settled_run::waits_at;
use crate::theorem::*;
use crate::woven::*;
use crate::ConnId;
use quic::amp::AmpEv;
use quic::datagram::PathId;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, trs_lawful};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;

verus! {

/// A connection born in the unit has sent no challenge.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_waits_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
    ensures
        waits_at(h, cfg, ls, run, units, k + 1, c),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_born_lawful(h, cfg, run, units, k, c);
    crate::chal_run::lemma_chal_born(h, cfg, run, units, k, c);
    let q = run[k + 1].slots[c].q.h3s.conn;
    let ps = q.paths.paths;
    let m = run[k + 1].slots[c].addrs;
    assert(run[k + 1].slots.contains_key(c)) by {
        crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
        reveal(world_ok);
        assert(led_of(run, units, k + 1).0.who.dom().contains(c));
    }
    crate::met_views::lemma_keys(h, cfg, run, units, k + 1, c);
    assert(ps.wf()) by {
        reveal(trs_lawful);
    }
    ps.lemma_wf();
    let l = ls[led_of(run, units, k + 1).0.who[c]];
    let a = acts_of(run, units, k + 1, c, k + 1);
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies waits_placed(h, cfg, l, a, tr(ps, p), m[p]) by {
        assert(ps.has(p));
        assert(ps.ever(p));
        reveal(waits_placed);
    }
    assert(waits_table(h, cfg, l, a, ps, m)) by {
        reveal(waits_table);
    }
    reveal(waits_at);
}

/// Another's transmit leaves the slot and its acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_waits_else(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, e: ConnId,
    now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: e, now }),
        e != c,
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        waits_at(h, cfg, ls, run, units, k, c),
    ensures
        waits_at(h, cfg, ls, run, units, k + 1, c),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_else_same(h, cfg, run, units, k, c, e, now);
    assert(acts_of(run, units, k + 1, c, k + 1) == acts_of(run, units, k, c, k)) by {
        reveal(acts_of);
    }
    reveal(waits_at);
}

/// The tables of a unit that feeds the connection: each path of the new one gained no challenge.
#[verifier::spinoff_prover]
proof fn lemma_fed_quiet(a: quic::api_spec::conn_view::SpecConn, b: quic::api_spec::conn_view::SpecConn, path: Option<PathId>, n: nat,
    m: Map<PathId, Addr>, m2: Map<PathId, Addr>, q: PathId)
    requires
        conn_fed(a, b, path, n),
        crate::recs::addrs_grew(m, m2),
        forall|p: PathId| #[trigger] a.paths.paths.has(p) <==> m.contains_key(p),
        forall|p: PathId| #[trigger] b.paths.paths.has(p) <==> m2.contains_key(p),
        a.paths.paths.wf(),
        m2.contains_key(q),
    ensures
        quiet_path(a.paths.paths, b.paths.paths, m, m2, q),
{
    reveal(conn_fed);
    let (ps, ps2) = (a.paths.paths, b.paths.paths);
    assert(ps2.has(q));
    assert(quic::api_spec::path_heard::tr_grew(tr(ps, q), tr(ps2, q)));
    assert forall|i: int| tr(ps, q).len() <= i < tr(ps2, q).len() implies !((#[trigger] tr(ps2, q)[i]) is Asked) by {
        assert(!quic::api_spec::conn_on::of_send(tr(ps2, q)[i]));
    }
    if m.contains_key(q) {
        assert(m2[q] == m[q]);
    } else {
        assert(!ps.has(q));
        assert(!ps.ever(q));
        ps.lemma_wf();
        assert(tr(ps, q).len() == 0);
    }
}

/// Any other unit sends nothing and puts no challenge in any path's history.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_waits_other(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !(units[k] is Transmit),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        lives_at(h, cfg, ls, run, units, k, c),
        waits_at(h, cfg, ls, run, units, k, c),
    ensures
        waits_at(h, cfg, ls, run, units, k + 1, c),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_both(h, cfg, run, units, k, c);
    let (old, new) = (run[k], run[k + 1]);
    let j = led_of(run, units, k).0.who[c];
    let (a, b) = (acts_of(run, units, k, c, k), acts_of(run, units, k, c, k + 1));
    assert(acts_of(run, units, k + 1, c, k + 1) == b) by {
        reveal(acts_of);
    }
    crate::met_units::lemma_unit_sends(h, cfg, run, units, k, c);
    crate::met_views::lemma_keys(h, cfg, run, units, k, c);
    crate::met_views::lemma_keys(h, cfg, run, units, k + 1, c);
    let (path, n) = crate::chal_still::lemma_fed_so(h, cfg, run, units, k, c);
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let (m, m2) = (old.slots[c].addrs, new.slots[c].addrs);
    assert(x.paths.paths.wf()) by {
        reveal(lives_at);
        reveal(trs_lawful);
    }
    assert forall|q: PathId| #[trigger] m2.contains_key(q) implies quiet_path(x.paths.paths, y.paths.paths, m, m2, q) by {
        lemma_fed_quiet(x, y, path, n, m, m2, q);
    }
    reveal(waits_at);
    crate::met_waits_table::lemma_waits_quiet(h, cfg, ls[j], a, b, x.paths.paths, y.paths.paths, m, m2);
}

/// What the view before a transmit says of its acts `b` and its slot's table.
#[verifier::opaque]
pub open spec fn own_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, s0: SpecSlot) -> bool {
    &&& b.len() > 0
    &&& crate::amps::no_drop(b)
    &&& s0.q.h3s.conn.paths.paths.wf()
    &&& table_told(h, b, s0.q.h3s.conn.paths.paths, s0.addrs)
    &&& waits_table(h, cfg, l, b, s0.q.h3s.conn.paths.paths, s0.addrs)
}

/// ... and of its sends `xs`, along its chain.
#[verifier::opaque]
pub open spec fn own_sends(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecServer, c: ConnId, now: u64, new: SpecServer,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>) -> bool {
    &&& starts(h, cfg, l, b, old.slots[c].q, old.slots[c].addrs, now)
    &&& settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b))
    &&& new.hist.is_prefix_of(h)
    &&& old.hist.len() <= new.hist.len()
    &&& sends_chain(old, c, now, new, chain, paths)
    &&& xs.len() == new.hist.len() - old.hist.len()
    &&& new.slots[c].addrs == old.slots[c].addrs
    &&& forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
        == chain[v + 1].h3s.conn.v_out_log().last().packets
    &&& addrs_apart(old.slots[c].addrs)
}

/// What the view before a transmit says of its acts `b`.
#[verifier::spinoff_prover]
proof fn lemma_own_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k, c),
        run[k].slots.contains_key(c),
        lives_at(h, cfg, ls, run, units, k, c),
        waits_at(h, cfg, ls, run, units, k, c),
    ensures
        own_before(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c]),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    assert(acts_of(run, units, k, c, k) == whole_of(run, units, k)[j]) by {
        reveal(acts_of);
    }
    crate::met_views::lemma_table_upto(h, cfg, run, units, k);
    assert(told_view(h, run, units, k, c));
    crate::paths_agree::lemma_view_no_drop(h, cfg, run, units, k, c);
    crate::met_views::lemma_acts_some(h, cfg, run, units, k, c);
    assert(run[k].slots[c].q.h3s.conn.paths.paths.wf()) by {
        reveal(lives_at);
        reveal(trs_lawful);
    }
    reveal(waits_at);
    reveal(own_before);
}

/// Its own transmit: each challenge it sends is placed with the wait its act gives it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_waits_own(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        sends_settled_at(h, cfg, ls, run, units, k),
        rtts_at(h, cfg, ls, run, units, k, c),
        road_view(h, cfg, ls, run, units, k, c),
        chals_at(h, cfg, ls, run, units, k, c),
        lives_at(h, cfg, ls, run, units, k, c),
        waits_at(h, cfg, ls, run, units, k, c),
    ensures
        waits_at(h, cfg, ls, run, units, k + 1, c),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_both(h, cfg, run, units, k, c);
    lemma_own_before(h, cfg, ls, run, units, k, c);
    let j = led_of(run, units, k).0.who[c];
    let (old, new) = (run[k], run[k + 1]);
    let (chain, paths, xs) = lemma_own_sent(h, cfg, ls, run, units, k, c, now);
    let b = whole_of(run, units, k)[j];
    let (r, o) = (new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
    lemma_waits_placed(h, cfg, ls[j], b, old, c, now, new, chain, paths, xs, r, o);
    assert(new.slots[c].addrs == old.slots[c].addrs);
    assert(led_of(run, units, k + 1).0.who[c] == j);
    reveal(waits_at);
}

/// `own_sends` from its parts.
proof fn lemma_own_pack(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecServer, c: ConnId, now: u64, new: SpecServer,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>)
    requires
        starts(h, cfg, l, b, old.slots[c].q, old.slots[c].addrs, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        new.hist.is_prefix_of(h),
        old.hist.len() <= new.hist.len(),
        sends_chain(old, c, now, new, chain, paths),
        xs.len() == new.hist.len() - old.hist.len(),
        new.slots[c].addrs == old.slots[c].addrs,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
            == chain[v + 1].h3s.conn.v_out_log().last().packets,
        addrs_apart(old.slots[c].addrs),
    ensures
        own_sends(h, cfg, l, b, old, c, now, new, chain, paths, xs),
{
    reveal(own_sends);
}

/// ... and of its sends.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_own_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64) -> (r: (
    Seq<SpecQuicServer>, Seq<PathId>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        sends_settled_at(h, cfg, ls, run, units, k),
        rtts_at(h, cfg, ls, run, units, k, c),
        road_view(h, cfg, ls, run, units, k, c),
        chals_at(h, cfg, ls, run, units, k, c),
        lives_at(h, cfg, ls, run, units, k, c),
    ensures
        ({
            let (chain, paths, xs) = r;
            let (old, new, j) = (run[k], run[k + 1], led_of(run, units, k).0.who[c]);
            let b = whole_of(run, units, k)[j];
            &&& own_sends(h, cfg, ls[j], b, old, c, now, new, chain, paths, xs)
            &&& new.slots[c].addrs == old.slots[c].addrs
            &&& acts_of(run, units, k + 1, c, k + 1) == woven(new.slots[c].q.h3s.conn.ld, old.slots[c].addrs, true,
                old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs)
            &&& led_of(run, units, k + 1).0.who[c] == j
        }),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_both(h, cfg, run, units, k, c);
    let (old, new) = (run[k], run[k + 1]);
    crate::chal_run::lemma_sent_led(h, cfg, run, units, k, c, now);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    crate::chal_live_run::lemma_sent_from(h, cfg, ls, run, units, k, c, now, chain, paths);
    let xs = crate::met_views::lemma_sent_woven(h, cfg, run, units, k, c, now, chain, paths);
    assert(acts_of(run, units, k, c, k) == whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) by {
        reveal(acts_of);
    }
    let j = led_of(run, units, k).0.who[c];
    lemma_own_pack(h, cfg, ls[j], whole_of(run, units, k)[j], old, c, now, new, chain, paths, xs);
    (chain, paths, xs)
}

/// The transmit's waits, from what the view before and its chain say: the sends', then the rest of the unit's.
#[verifier::spinoff_prover]
proof fn lemma_waits_placed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecServer, c: ConnId, now: u64, new: SpecServer,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>, r: quic::api_spec::ld_run::LdRun, o: int)
    requires
        own_before(h, cfg, l, b, old.slots[c]),
        own_sends(h, cfg, l, b, old, c, now, new, chain, paths, xs),
    ensures
        waits_table(h, cfg, l, woven(r, old.slots[c].addrs, true, o, b, xs), new.slots[c].q.h3s.conn.paths.paths, new.slots[c].addrs),
{
    reveal(own_before);
    reveal(own_sends);
    crate::chal_unit::lemma_unit_sent(h, old, c, now, new, chain, paths, xs);
    assert(chain.len() > xs.len() && chain[0] == old.slots[c].q);
    crate::met_waits_table::lemma_waits_transmit(h, cfg, l, b, old.slots[c], now, old.hist.len() as int, chain, paths, xs, r, o);
    lemma_waits_after(h, cfg, l, b, old, c, now, new, chain, paths, xs, r, o);
}

/// ... and recovery's steps after the last send, and the poll that found nothing to send, keep them.
#[verifier::spinoff_prover]
proof fn lemma_waits_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecServer, c: ConnId, now: u64, new: SpecServer,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>, r: quic::api_spec::ld_run::LdRun, o: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        xs.len() == new.hist.len() - old.hist.len(),
        new.slots[c].addrs == old.slots[c].addrs,
        waits_table(h, cfg, l, weave(r, old.slots[c].addrs, true, o, b, xs, xs.len() as int), chain[xs.len() as int].h3s.conn.paths.paths,
            old.slots[c].addrs),
    ensures
        waits_table(h, cfg, l, woven(r, old.slots[c].addrs, true, o, b, xs), new.slots[c].q.h3s.conn.paths.paths, new.slots[c].addrs),
{
    let m = old.slots[c].addrs;
    let k = xs.len() as int;
    let a = weave(r, m, true, o, b, xs, k);
    let ys = run_acts(r, m, stop(r, true, o, xs, k), r.steps.len() as int);
    let z = woven(r, m, true, o, b, xs);
    assert(z == join(a, ys));
    assert(a.is_prefix_of(z)) by {
        assert(z.take(a.len() as int) =~= a);
    }
    let ck = chain[k].h3s.conn.paths.paths;
    let q = new.slots[c].q;
    assert(chain.last() == q);
    let p2 = q.h3s.conn.paths.paths;
    if q != chain[k] {
        assert(transmit_step(chain[k], now, q, None, Seq::empty()));
        crate::chal_poll::lemma_send_none(chain[k], now, q);
    }
    assert forall|v: PathId| #[trigger] m.contains_key(v) implies quiet_path(ck, p2, m, m, v) by {
        if q != chain[k] {
            reveal(quic::api_spec::path_heard::tr_same);
        }
        assert(tr(p2, v) == tr(ck, v));
    }
    crate::met_waits_table::lemma_waits_quiet(h, cfg, l, a, z, ck, p2, m, m);
}

} // verus!
