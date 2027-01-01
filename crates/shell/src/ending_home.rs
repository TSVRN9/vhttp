//! A transmit that ends its connection, up to its last datagram sent while open: what loss recovery did there is what it did of a connection still
//! open, so the life woven up to there holds what an open slot's does (`home_run::home_slot`); closes and nothing else follow.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
use crate::master::recovery::settled;
use crate::home_fired::{all_due, lemma_due_upto};
use crate::decided::{agrees, all_judged};
use crate::fits_run::lemma_polls_home;
use crate::home_ack::{apart_all, lemma_stands_pkts, stands};
use crate::home_cc::stayed_by;
use crate::home_full::{goes_on, lemma_apart_first, lemma_on_woven, puts_all, steps_all};
use crate::home_lasting::*;
use crate::settling::{all_to, lemma_rulings_say};
use crate::strip::*;
use crate::judged_run::lemma_pkts_cat;
use crate::home_ack::one_addr;
use crate::home_end::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::late::given_too;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::probe_at::*;
use crate::probe_owed::*;
use crate::recovered::*;
use crate::ruling::risen;
use crate::probe_owed::made_for;
use crate::recs::*;
use crate::settling::*;
use crate::theorem::*;
use crate::live_rx::opened_live;
use crate::ruling::rulings;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::gone_told;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_take;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::lone;
use crate::wrote::*;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents, LdRun, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::{lost_by, unfired};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::polls_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::lemma_unmarked_last;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::fired_right;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::floors;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_floor::named_got;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::ack_tp_in;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::last_dgram;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;

verus! {

/// The slot as the unit's `k`th datagram left it.
pub open spec fn slot_at(s: SpecSlot, chain: Seq<SpecQuicServer>, k: int) -> SpecSlot {
    SpecSlot { q: chain[k], ..s }
}

/// The unit's datagrams are in the order it sent them in.
proof fn lemma_chain_from(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, k: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= k <= new.hist.len() - old.hist.len(),
    ensures
        chain[k].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + k,
        chain[k].h3s.conn.v_out_log().is_prefix_of(new.slots[c].q.h3s.conn.v_out_log()),
{
    let (n0, s0, n) = (old.hist.len() as int, old.slots[c], new.hist.len() - old.hist.len());
    lemma_chain_log(new.hist, n0, s0, now, paths, chain, n, k);
    let (ps, cs) = (paths.skip(k), chain.skip(k));
    assert forall|j: int| 0 <= j < n - k implies #[trigger] sent_at(new.hist, n0 + k, s0, now, ps, cs, j) by {
        assert(sent_at(new.hist, n0, s0, now, paths, chain, k + j));
    }
    lemma_chain_log(new.hist, n0 + k, s0, now, ps, cs, n - k, n - k);
    assert(cs[0] == chain[k] && cs[n - k] == chain[n]);
    let (p, q) = (chain[n], chain[n + 1]);
    assert(q == new.slots[c].q);
    if q != p {
        quictls::qsg::sends::lemma_sent_transmit(p, now, q, None, Seq::empty());
    }
    let (a, b, d) = (chain[k].h3s.conn.v_out_log(), p.h3s.conn.v_out_log(), q.h3s.conn.v_out_log());
    assert(b.is_prefix_of(d));
    assert(a =~= d.take(a.len() as int)) by {
        assert forall|i: int| 0 <= i < a.len() implies a[i] == d[i] by {
            assert(a[i] == b.take(a.len() as int)[i]);
            assert(b[i] == d.take(b.len() as int)[i]);
        }
    }
}

/// The state of the unit's last datagram sent while open holds, of the life woven up to it, what an open slot holds.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_home(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let m = w.ls[j].acts.len() as int;
            let n = slot_at(run[i].slots[c], chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, y.n - m);
            let g = woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], w2.ls[j].acts.skip(m).take(y.n - m));
            &&& n.q.h3s.conn.v_phase_spec() is Open && n.q.h3s.conn.ld == y.r
            &&& home_slot(h, cfg, ls[j], n, g, run[i].last_now, x)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let now = u->Transmit_now;
    let j = w.who[c];
    let (l, b, m, s) = (ls[j], fs[j], w.ls[j].acts.len() as int, old.slots[c]);
    let xs = w2.ls[j].acts.skip(m);
    let k = y.n - m;
    let zs = xs.take(k);
    let e = s.q.h3s.conn.ld;
    let o = e.steps.len() as int;
    crate::home_tally::lemma_hist_in(h, cfg, run, units, i);
    crate::home_tally::lemma_hist_in(h, cfg, run, units, i + 1);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_ending_chain(h, cfg, run, units, i, c);
    let (chain, paths) = chain_of(old, c, now, new);
    lemma_unit_at(h, cfg, run, units, i);
    assert(life_grows(w.ls[j], w2.ls[j])) by {
        reveal(unit_at);
    }
    lemma_ending_before(h, cfg, ls, run, units, i, c, x);
    lemma_ending_state(h, old, c, now, new, chain, paths, k);
    let n = slot_at(s, chain, k);
    let t = chain[k].h3s.conn.now;
    lemma_ending_sent(h, cfg, ls, run, units, i, c, x, y);
    assert(crate::late::delays_as(h, cfg, l, b, n.q.h3s.conn.ld, o, n.q.h3s.conn.ld.steps.len() as int)) by {
        lemma_ending_mad(h, cfg, ls, run, units, i, c, x);
        lemma_chain_quiet(old, c, now, new, chain, paths, k, t);
        crate::late::lemma_delays_by(h, cfg, l, b, n.q.h3s.conn.ld, o, n.q.h3s.conn.ld.steps.len() as int, ack_tp_in(s.q.log).mad);
    }
    lemma_quiet_slot(h, cfg, l, s, n, b, zs, true, old.last_now, x);
}

/// The datagrams it sent up to there are those of its states.
#[verifier::spinoff_prover]
proof fn lemma_ending_datagrams(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        ({
            let j = led_of(run, units, i).0.who[c];
            let m = led_of(run, units, i).0.ls[j].acts.len() as int;
            m <= n <= led_of(run, units, i + 1).0.ls[j].acts.len() && n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
    ensures
        ({
            let (old, now, new) = (run[i], units[i]->Transmit_now, run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let m = w.ls[j].acts.len() as int;
            let chain = chain_of(old, c, now, new).0;
            w2.ls[j].acts.skip(m).take(n - m) == sent_acts(old.hist.len() as int, old.slots[c].q, chain[n - m], n - m, crate::sealed::unit_gens(old, c, now, new))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let now = u->Transmit_now;
    let j = w.who[c];
    let (m, s) = (w.ls[j].acts.len() as int, old.slots[c]);
    let k = n - m;
    let zs = w2.ls[j].acts.skip(m).take(k);
    lemma_ending_chain(h, cfg, run, units, i, c);
    let (chain, paths) = chain_of(old, c, now, new);
    let gs = crate::sealed::unit_gens(old, c, now, new);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_acts_sent(old, u, new, w, w2, c);
    lemma_chain_from(old, c, now, new, chain, paths, k);
    let ys = sent_acts(old.hist.len() as int, s.q, chain[k], k, gs);
    assert(zs =~= ys) by {
        assert forall|v: int| 0 <= v < k implies zs[v] == ys[v] by {
            let mm = s.q.h3s.conn.v_out_log().len() as int;
            assert(chain[k].h3s.conn.v_out_log()[mm + v] == new.slots[c].q.h3s.conn.v_out_log().take(mm + k)[mm + v]);
        }
    }
}

/// ... and each packet given up on the way there made room for one of them.
#[verifier::spinoff_prover]
proof fn lemma_ending_made(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, s) = (w.who[c], run[i].slots[c]);
            let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            made_for(h, cfg, l, y.r, y.addrs, true, s.q.h3s.conn.ld.steps.len() as int, b, zs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let now = u->Transmit_now;
    let j = w.who[c];
    let (l, b, m, s) = (ls[j], fs[j], w.ls[j].acts.len() as int, old.slots[c]);
    let xs = w2.ls[j].acts.skip(m);
    let k = y.n - m;
    let zs = xs.take(k);
    let e = s.q.h3s.conn.ld;
    let o = e.steps.len() as int;
    let (chain, paths) = chain_of(old, c, now, new);
    lemma_ending_chain(h, cfg, run, units, i, c);
    lemma_ending_before(h, cfg, ls, run, units, i, c, x);
    lemma_ending_state(h, old, c, now, new, chain, paths, k);
    // what it sent
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent && sent_or_said(zs[v]) && tame(zs[v]) by {
        assert(zs[v] == w2.ls[j].acts[m + v]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_ends_risen(h, cfg, ls, run, units, i, c, x, y);
    assert(tied(sents(y.r.steps), flights(h, b) + flights(h, zs), y.addrs)) by {
        reveal(starts_at);
    }
    let gs = crate::sealed::unit_gens(old, c, now, new);
    lemma_ending_datagrams(h, cfg, run, units, i, c, y.n);
    let ys = sent_acts(old.hist.len() as int, s.q, chain[k], k, gs);
    lemma_ending_spaced(h, old, c, now, new, chain, paths, gs, k);
    assert(y.r.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    lemma_made_sent(h, cfg, l, y.r, y.addrs, e, b, zs, y.addrs);
}

/// What it sent up to there, as `home_run::lemma_quiet_slot` asks.
#[verifier::spinoff_prover]
proof fn lemma_ending_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, s) = (w.who[c], run[i].slots[c]);
            let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            &&& forall|v: int| 0 <= v < zs.len() ==> sent_or_said(#[trigger] zs[v])
            &&& risen(h, b, zs)
            &&& tied(sents(y.r.steps), flights(h, b) + flights(h, zs), y.addrs)
            &&& made_for(h, cfg, l, y.r, y.addrs, true, s.q.h3s.conn.ld.steps.len() as int, b, zs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let now = u->Transmit_now;
    let j = w.who[c];
    let (l, b, m, s) = (ls[j], fs[j], w.ls[j].acts.len() as int, old.slots[c]);
    let xs = w2.ls[j].acts.skip(m);
    let k = y.n - m;
    let zs = xs.take(k);
    let e = s.q.h3s.conn.ld;
    let o = e.steps.len() as int;
    let (chain, paths) = chain_of(old, c, now, new);
    lemma_ending_chain(h, cfg, run, units, i, c);
    lemma_ending_before(h, cfg, ls, run, units, i, c, x);
    lemma_ending_state(h, old, c, now, new, chain, paths, k);
    // what it sent
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent && sent_or_said(zs[v]) && tame(zs[v]) by {
        assert(zs[v] == w2.ls[j].acts[m + v]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_ends_risen(h, cfg, ls, run, units, i, c, x, y);
    assert(tied(sents(y.r.steps), flights(h, b) + flights(h, zs), y.addrs)) by {
        reveal(starts_at);
    }
    lemma_ending_made(h, cfg, ls, run, units, i, c, x, y);
}

/// The chain of the unit's states, from a connection with a history.
pub proof fn lemma_ending_chain(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
    ensures
        ({
            let (old, now, new) = (run[i], units[i]->Transmit_now, run[i + 1]);
            &&& sends_chain(old, c, now, new, chain_of(old, c, now, new).0, chain_of(old, c, now, new).1)
            &&& now == old.last_now
            &&& rec_at(old.slots[c].q.h3s.conn, now)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let w = led_of(run, units, i).0;
    let now = u->Transmit_now;
    let j = w.who[c];
    let s = old.slots[c];
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(old.slots.dom().contains(c));
    assert(sent_ok(old, c, now, new) && now == old.last_now);
    assert(conn_rec(old.hist, w.ls[j].acts, s.q.h3s.conn, s.addrs, old.last_now)) by {
        reveal(unit_at);
    }
    assert(rec_at(s.q.h3s.conn, now)) by {
        reveal(conn_rec);
    }
    let found = crate::gens::lemma_chain_is(old, c, now, new);
    assert(sends_chain(old, c, now, new, found.0, found.1));
}

/// The life before the unit, at its view.
#[verifier::spinoff_prover]
proof fn lemma_ending_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
    ensures
        ({
            let (j, s) = (led_of(run, units, i).0.who[c], run[i].slots[c]);
            let (l, b, e) = (ls[j], whole_of(run, units, i)[j], s.q.h3s.conn.ld);
            &&& home_slot(h, cfg, l, s, b, run[i].last_now, x)
            &&& lone(s.q, 0) && one_addr(s.addrs, 0, x) && sync(h, cfg, l, b, e.now_state(), 0, x)
            &&& b.len() > 0 && (b[0] is Opened || b[0] is Refused) && given_too(h, cfg, l, b, e.now_state()) && owes_told(h, cfg, l, b, e.now_state())
        }),
{
    hide(server_ok_run);
    let (old, w, w2, fs) = (run[i], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    crate::home_tally::lemma_hist_in(h, cfg, run, units, i);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && life_grows(w.ls[j], w2.ls[j])) by {
        reveal(unit_at);
    }
    crate::home_tally::lemma_tally_upto(h, cfg, ls, run, units, i);
    crate::probe_at::lemma_owes_upto(h, cfg, ls, run, units, i);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, i);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, i);
    assert(w.ls[j].tp == ls[j].tp);
    lemma_owes_before(h, cfg, ls, old, w, fs, c);
    crate::home_rtt::lemma_home_upto(h, cfg, ls, run, units, i, x);
    assert(home_slot(h, cfg, ls[j], old.slots[c], fs[j], old.last_now, x)) by {
        reveal(home_at);
    }
    reveal(home_slot);
}

/// The state of the `k`th datagram, `k > 0`, of a chain whose history there is read: open, and reached by polls alone.
#[verifier::spinoff_prover]
proof fn lemma_ending_state(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, k: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        rec_at(old.slots[c].q.h3s.conn, now),
        0 < k <= new.hist.len() - old.hist.len(),
        crate::rooms::ran(chain, k),
        lone(old.slots[c].q, 0),
    ensures
        chain[k].h3s.conn.v_phase_spec() is Open,
        chain[k].h3s.conn.now <= now,
        lone(chain[k], 0),
        quiet_on(old.slots[c], slot_at(old.slots[c], chain, k)),
        ({
            let (e, r, o) = (old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
            &&& r.grew(e) && hushed(r, o) && unfired(r, o) && lost_by(r, o, chain[k].h3s.conn.now)
        }),
{
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k - 1));
    quictls::hearing::lemma_sent_open(chain[k - 1], now, chain[k], Some(paths[k - 1]), new.hist[old.hist.len() + k - 1]->Sent_bytes);
    lemma_chain_quiet(old, c, now, new, chain, paths, k, chain[k].h3s.conn.now);
    lemma_chain_now(old, c, now, new, chain, paths, k);
    lemma_calm_hushed(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld);
    lemma_unmarked_last(chain[k].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
    reveal(fired_right);
}

/// ... and made room only between datagrams.
proof fn lemma_ending_spaced(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, gs: Seq<Seq<nat>>, k: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> rec_at(old.slots[c].q.h3s.conn, now),
        0 <= k <= new.hist.len() - old.hist.len(),
        chain[k].h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let xs = sent_acts(old.hist.len() as int, old.slots[c].q, chain[k], k, gs);
            &&& sents(chain[k].h3s.conn.ld.steps).len() == sents(old.slots[c].q.h3s.conn.ld.steps).len() + flights(h, xs).len()
            &&& spaced(h, old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, xs)
        }),
{
    lemma_spaced_chain(h, old, c, now, new, chain, paths, gs, k);
}

/// ... no later than the unit's time.
proof fn lemma_chain_now(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, k: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        rec_at(old.slots[c].q.h3s.conn, now),
        0 <= k <= new.hist.len() - old.hist.len(),
    ensures
        chain[k].h3s.conn.v_phase_spec() is Open ==> rec_at(chain[k].h3s.conn, now),
    decreases k,
{
    if k > 0 {
        lemma_chain_now(old, c, now, new, chain, paths, k - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k - 1));
        quictls::qsg::recs::lemma_rec_transmit(chain[k - 1], now, chain[k], Some(paths[k - 1]), new.hist[old.hist.len() + k - 1]->Sent_bytes);
    }
}

/// Once recovery's history holds every packet sent, what is sent after it joins the woven life as it is.
pub proof fn lemma_woven_shut(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, zs: Seq<Act>, us: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
        stop(r, true, o, zs, zs.len() as int) == r.steps.len(),
        forall|v: int| 0 <= v < us.len() ==> !is_rec(#[trigger] us[v]),
    ensures
        woven(r, addrs, true, o, b, zs + us) == put_all(woven(r, addrs, true, o, b, zs), us),
{
    let (xs, k, len) = (zs + us, zs.len() as int, r.steps.len() as int);
    lemma_weave_shut(r, addrs, o, b, zs, us, us.len() as int);
    assert(us.take(us.len() as int) =~= us);
    lemma_stop_shut(r, o, zs, us, us.len() as int);
    assert(run_acts(r, addrs, len, len) =~= Seq::<Act>::empty());
    let (f, g) = (weave(r, addrs, true, o, b, xs, xs.len() as int), woven(r, addrs, true, o, b, zs));
    assert(join(f, Seq::<Act>::empty()) =~= f);
}

proof fn lemma_marks_first(zs: Seq<Act>, us: Seq<Act>, n: int)
    requires
        0 <= n <= zs.len(),
    ensures
        marks_in(zs + us, true, n) == marks_in(zs, true, n),
    decreases n,
{
    if n > 0 {
        lemma_marks_first(zs, us, n - 1);
        assert((zs + us)[n - 1] == zs[n - 1]);
    }
}

proof fn lemma_stop_shut(r: LdRun, o: int, zs: Seq<Act>, us: Seq<Act>, v: int)
    requires
        0 <= o <= r.steps.len(),
        0 <= v <= us.len(),
        stop(r, true, o, zs, zs.len() as int) == r.steps.len(),
    ensures
        stop(r, true, o, zs + us, zs.len() + v) == r.steps.len(),
    decreases v,
{
    let (xs, k) = (zs + us, zs.len() as int);
    lemma_marks_first(zs, us, k);
    lemma_marks_grow(xs, k, k + v);
    crate::judged_run::lemma_nth_mono(r.steps, true, o, marks_in(xs, true, k), marks_in(xs, true, k + v));
}

proof fn lemma_marks_grow(xs: Seq<Act>, m: int, n: int)
    requires
        0 <= m <= n,
    ensures
        marks_in(xs, true, m) <= marks_in(xs, true, n),
    decreases n - m,
{
    if m < n {
        lemma_marks_grow(xs, m, n - 1);
    }
}

pub proof fn lemma_weave_first(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, zs: Seq<Act>, us: Seq<Act>, n: int)
    requires
        0 <= n <= zs.len(),
    ensures
        weave(r, addrs, true, o, b, zs + us, n) == weave(r, addrs, true, o, b, zs, n),
    decreases n,
{
    lemma_marks_first(zs, us, n);
    if n > 0 {
        lemma_weave_first(r, addrs, o, b, zs, us, n - 1);
        lemma_marks_first(zs, us, n - 1);
        assert((zs + us)[n - 1] == zs[n - 1]);
    }
}

proof fn lemma_weave_shut(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, zs: Seq<Act>, us: Seq<Act>, v: int)
    requires
        0 <= o <= r.steps.len(),
        0 <= v <= us.len(),
        stop(r, true, o, zs, zs.len() as int) == r.steps.len(),
        forall|t: int| 0 <= t < us.len() ==> !is_rec(#[trigger] us[t]),
    ensures
        weave(r, addrs, true, o, b, zs + us, zs.len() + v) == put_all(woven(r, addrs, true, o, b, zs), us.take(v)),
    decreases v,
{
    let (xs, k, len) = (zs + us, zs.len() as int, r.steps.len() as int);
    let g = woven(r, addrs, true, o, b, zs);
    assert(run_acts(r, addrs, len, len) =~= Seq::<Act>::empty());
    if v == 0 {
        lemma_weave_first(r, addrs, o, b, zs, us, k);
        let f = weave(r, addrs, true, o, b, zs, k);
        assert(join(f, Seq::<Act>::empty()) =~= f);
        assert(us.take(0) =~= Seq::<Act>::empty());
    } else {
        lemma_weave_shut(r, addrs, o, b, zs, us, v - 1);
        lemma_stop_shut(r, o, zs, us, v - 1);
        lemma_stop_shut(r, o, zs, us, v);
        let f = put(weave(r, addrs, true, o, b, xs, k + v - 1), xs[k + v - 1]);
        assert(join(f, Seq::<Act>::empty()) =~= f);
        assert(xs[k + v - 1] == us[v - 1]);
        assert(us.take(v).drop_last() =~= us.take(v - 1) && us.take(v).last() == us[v - 1]);
    }
}

/// The history that such a unit's last open datagram left holds every packet the life sent up to it.
pub proof fn lemma_ending_full(h: Seq<Ev>, r: LdRun, e: LdRun, b: Seq<Act>, zs: Seq<Act>, addrs: Map<PathId, Addr>)
    requires
        r.grew(e),
        tied(sents(r.steps), flights(h, b) + flights(h, zs), addrs),
        sents(e.steps).len() == flights(h, b).len(),
    ensures
        stop(r, true, e.steps.len() as int, zs, zs.len() as int) == r.steps.len(),
{
    let o = e.steps.len() as int;
    assert(o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    let c = marks_in(zs, true, zs.len() as int);
    let n = crate::woven::nth_mark(r.steps, true, o, c);
    crate::judged_run::lemma_flights_marks(h, zs, zs.len() as int);
    assert(zs.take(zs.len() as int) =~= zs);
    assert(r.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    assert(sents(r.steps).len() == flights(h, b).len() + c) by {
        reveal(tied);
    }
    crate::judged_run::lemma_nth_mono(r.steps, true, o, c, c);
    if n < r.steps.len() {
        crate::home_cc::lemma_nth_exact(r.steps, o, c);
        lemma_sents_take(r.steps, n);
        lemma_sents_upto(r.steps, n + 1);
    }
}

proof fn lemma_sents_upto(s: Seq<LdStep>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        sents(s.take(n)).len() <= sents(s).len(),
    decreases s.len() - n,
{
    if n < s.len() {
        lemma_sents_take(s, n);
        lemma_sents_upto(s, n + 1);
    } else {
        assert(s.take(n) =~= s);
    }
}

/// ... the whole of it woven by the history that the transmit ended with.
#[verifier::spinoff_prover]
proof fn lemma_split_woven(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let o = e.ld.steps.len() as int;
            &&& 0 <= j < w.ls.len() && j < w2.ls.len()
            &&& 0 <= o <= end_ld(run[i], units[i]->Transmit_now, run[i + 1], c).steps.len()
            &&& whole_of(run, units, i + 1)[j] == woven(end_ld(run[i], units[i]->Transmit_now, run[i + 1], c), run[i + 1].slots[c].addrs, true, o, whole_of(run, units, i)[j],
                w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len()) by {
        reveal(unit_at);
        assert(old.slots.dom().contains(c));
    }
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert(old.slots.dom().contains(c)) by {
        reveal(unit_at);
    }
    assert(ending_unit(old, new, c));
    lemma_leads(old, u, new, w, w2, h, c);
    assert(ends_here(old, u, new, w2, j));
    lemma_ends_shape(h, old, u, new, w, w2, fs, j);
}

/// Past the flights that recovery's history ends with, the unit's other acts are only put on.
#[verifier::spinoff_prover]
proof fn lemma_split_join(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, k: int)
    requires
        0 <= o <= r.steps.len(),
        0 <= k <= xs.len(),
        stop(r, true, o, xs.take(k), xs.take(k).len() as int) == r.steps.len(),
        forall|v: int| 0 <= v < xs.len() ==> !is_rec(#[trigger] xs[v]),
    ensures
        woven(r, addrs, true, o, b, xs) == put_all(woven(r, addrs, true, o, b, xs.take(k)), xs.skip(k)),
{
    let (zs, us) = (xs.take(k), xs.skip(k));
    assert(zs + us =~= xs);
    assert forall|v: int| 0 <= v < us.len() implies !is_rec(#[trigger] us[v]) by {
        assert(us[v] == xs[k + v]);
    }
    lemma_woven_shut(r, addrs, o, b, zs, us);
}

/// The life that a transmit ended: the one its last open datagram left, then closes. With none sent while open, the closes join the life before.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_split(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts, whole_of(run, units, i)[j]);
            let xs = a.skip(m);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent
            &&& forall|v: int| 0 <= v < xs.len() && y.n <= m + v ==> quit_act(#[trigger] xs[v])
            &&& forall|v: int| 0 < v <= run[i + 1].hist.len() - run[i].hist.len()
                && (#[trigger] chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0[v]).h3s.conn.v_phase_spec() is Open ==> y.n >= m + v
            &&& y.n <= m ==> whole_of(run, units, i + 1)[j] == put_all(b, xs)
            &&& y.n > m ==> {
                &&& y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld)
                &&& tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs) && polls_on(y.r, e.ld.steps.len() as int)
                &&& y.r == chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0[y.n - m].h3s.conn.ld
                &&& crate::rooms::ran(chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, y.n - m)
                &&& y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
                &&& end_ld(run[i], units[i]->Transmit_now, run[i + 1], c) == y.r
                &&& whole_of(run, units, i + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, b, xs.take(y.n - m)), xs.skip(y.n - m))
            }
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let y = lemma_transmit_ends(h, cfg, run, units, i, c);
    let j = w.who[c];
    let (a, a2, b) = (w.ls[j].acts, w2.ls[j].acts, fs[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let e = old.slots[c].q.h3s.conn;
    let o = e.ld.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_split_sent(h, cfg, run, units, i, c, y);
    lemma_split_woven(h, cfg, run, units, i, c);
    let r = end_ld(old, u->Transmit_now, new, c);
    assert(unit_ok(old, u, new) && u->Transmit_now == units[i]->Transmit_now) by {
        reveal(unit_at);
    }
    let addrs = new.slots[c].addrs;
    assert forall|v: int| 0 <= v < xs.len() implies !is_rec(#[trigger] xs[v]) by {
        assert(xs[v] is Sent);
    }
    let k = if y.n <= m { 0 } else { y.n - m };
    if y.n <= m {
        assert(r == e.ld);
        assert(xs.take(k) =~= Seq::<Act>::empty() && xs.skip(k) =~= xs);
        lemma_nth_in(r, o, xs.take(k));
        lemma_woven_none(r, addrs, o, b);
    } else {
        assert(r == y.r);
        assert(addrs == old.slots[c].addrs) by {
            reveal(unit_at);
        }
        assert(addrs == y.addrs);
        lemma_split_open(h, cfg, run, units, i, c, y);
    }
    lemma_split_join(r, addrs, o, b, xs, k);
    y
}

/// What it sent: datagrams, closes from the `y.n`th act on.
#[verifier::spinoff_prover]
proof fn lemma_split_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, a2) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
            a.is_prefix_of(a2) && closes_from(a2, y.n)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let m = w.ls[j].acts.len() as int;
            let xs = w2.ls[j].acts.skip(m);
            &&& forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent
            &&& forall|v: int| 0 <= v < xs.len() && y.n <= m + v ==> quit_act(#[trigger] xs[v])
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2) = (w.ls[j].acts, w2.ls[j].acts);
    let m = a.len() as int;
    let xs = a2.skip(m);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == a2[m + v]);
    }
    assert forall|v: int| 0 <= v < xs.len() && y.n <= m + v implies quit_act(#[trigger] xs[v]) by {
        reveal(closes_from);
        assert(xs[v] == a2[m + v]);
    }
}

/// The history that the last open datagram left holds every packet of the life up to it.
#[verifier::spinoff_prover]
proof fn lemma_split_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let m = w.ls[j].acts.len() as int;
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            stop(y.r, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, zs, zs.len() as int) == y.r.steps.len()
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let b = whole_of(run, units, i)[j];
    let m = w.ls[j].acts.len() as int;
    let zs = w2.ls[j].acts.skip(m).take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    crate::home_tally::lemma_hist_in(h, cfg, run, units, i + 1);
    lemma_ends_start(h, cfg, run, units, i, c, y);
    assert(tied(sents(y.r.steps), flights(h, b) + flights(h, zs), y.addrs)) by {
        reveal(starts_at);
    }
    lemma_ending_full(h, y.r, e, b, zs, y.addrs);
}

proof fn lemma_nth_in(r: LdRun, o: int, zs: Seq<Act>)
    requires
        o == r.steps.len(),
        zs.len() == 0,
    ensures
        stop(r, true, o, zs, zs.len() as int) == r.steps.len(),
{
}

/// No step, no act of recovery's.
proof fn lemma_woven_none(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>)
    requires
        o == r.steps.len(),
    ensures
        woven(r, addrs, true, o, b, Seq::empty()) == b,
{
    let z = Seq::<Act>::empty();
    assert(stop(r, true, o, z, 0) == o);
    assert(run_acts(r, addrs, o, o) =~= z);
    assert(join(b, z) =~= b);
}

/// The life woven up to the last open datagram, of a client that stayed: what it holds as a whole.
pub open spec fn woven_open(h: Seq<Ev>, b: Seq<Act>, zs: Seq<Act>, g: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, x: Addr) -> bool {
    &&& stayed_by(h, g, r, addrs, x)
    &&& all_judged(h, g)
    &&& all_to(h, g, x)
    &&& g.len() >= b.len() && g.take(b.len() as int) == b
    &&& forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Opened)
}

/// ... the facts of it that need no step of the history.
#[verifier::spinoff_prover]
proof fn lemma_open_holds(h: Seq<Ev>, b: Seq<Act>, zs: Seq<Act>, r: LdRun, e: LdRun, addrs: Map<PathId, Addr>, full: Seq<Act>, us: Seq<Act>, x: Addr)
    requires
        b.len() > 0 && (b[0] is Opened || b[0] is Refused),
        r.grew(e),
        starts_at(h, r, true, e.steps.len() as int, b, zs, addrs),
        stop(r, true, e.steps.len() as int, zs, zs.len() as int) == r.steps.len(),
        homed(r, 0) && unreset(r),
        one_addr(addrs, 0, x),
        homebody(h, b, x) && homebody(h, zs, x),
        forall|v: int| 0 <= v < zs.len() ==> (#[trigger] zs[v]) is Sent,
        full == put_all(woven(r, addrs, true, e.steps.len() as int, b, zs), us),
        forall|v: int| 0 <= v < us.len() ==> !is_rec(#[trigger] us[v]),
        apart_all(pkts(h, full)),
    ensures
        woven_open(h, b, zs, woven(r, addrs, true, e.steps.len() as int, b, zs), r, addrs, x),
{
    let (o, n, len) = (e.steps.len() as int, zs.len() as int, r.steps.len() as int);
    let g = woven(r, addrs, true, o, b, zs);
    assert(o <= len) by {
        reveal(LdRun::grew);
    }
    // the steps after the last datagram are none
    assert(g == weave(r, addrs, true, o, b, zs, n)) by {
        let f = weave(r, addrs, true, o, b, zs, n);
        assert(run_acts(r, addrs, len, len) =~= Seq::<Act>::empty());
        assert(join(f, Seq::<Act>::empty()) =~= f);
    }
    assert(zs.take(n) =~= zs);
    lemma_judged_weave(h, r, addrs, true, o, b, zs, addrs, n);
    lemma_judged_woven(h, r, addrs, true, o, b, zs, addrs);
    lemma_woven_home(h, r, addrs, true, o, b, zs, x);
    let q = |y: Act| !(y is Opened);
    assert(steps_all(r, addrs, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            let k = choose|k: int| 0 <= k < ys.len() && ys[k] == y;
            assert(is_rec(ys[k]));
        }
    }
    assert(puts_all(zs, q)) by {
        reveal(puts_all);
        assert forall|k: int, a: Seq<Act>| 0 <= k < zs.len() && !is_rec(zs[k]) implies q(#[trigger] moved(a, zs[k])) by {
            assert(zs[k] is Sent);
        }
    }
    lemma_on_woven(r, addrs, true, o, b, zs, q);
    assert(g.len() >= b.len() && g.take(b.len() as int) == b && forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Opened) && home_act(h, g[i], x)) by {
        reveal(goes_on);
    }
    assert(homebody(h, g, x)) by {
        reveal(homebody);
        assert forall|i: int| 0 <= i < g.len() implies home_act(h, #[trigger] g[i], x) by {
            if i < b.len() {
                assert(g.take(b.len() as int)[i] == b[i]);
            }
        }
    }
    // its packets are some of the whole life's
    lemma_put_all_at(g, us);
    assert(g =~= full.take(g.len() as int));
    lemma_pkts_cat(h, g, full.skip(g.len() as int));
    assert(g + full.skip(g.len() as int) =~= full);
    lemma_apart_first(pkts(h, g), pkts(h, full));
    assert(slot_addr(addrs, 0) == x) by {
        crate::home_run::lemma_slot_zero();
        assert(holds_slot(addrs, 0, 0));
    }
    assert(stayed_by(h, g, r, addrs, x)) by {
        reveal(stayed_by);
    }
    crate::home_run::lemma_slot_zero();
    assert(ld_ok(r) && tied(sents(r.steps), flights(h, b) + flights(h, zs), addrs)) by {
        reveal(starts_at);
    }
    assert(flights(h, g) == flights(h, b) + flights(h, zs));
    assert(r.steps.take(len) =~= r.steps);
    assert(ld_ok(r));
    assert(homed(r, path_slot(0)) && unreset(r));
    assert(one_addr(addrs, 0, x));
    assert(sents(r.steps.take(len)) == sents(r.steps));
    assert(agrees(g, r, len));
    assert(homebody(h, g, x) && g.len() > 0);
    assert(g[0] == b[0]) by {
        assert(g.take(b.len() as int)[0] == b[0]);
    }
    assert(stands(h, g, r, len, addrs, 0, x)) by {
        reveal(stands);
    }
    lemma_stands_pkts(h, g, r, len, addrs, 0, x);
}

/// The life that such a unit left is that one woven up to the last open datagram, and then closes.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_stays(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts, whole_of(run, units, i)[j]);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
            &&& whole_of(run, units, i + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, b, a.skip(m).take(y.n - m)), a.skip(m).skip(y.n - m))
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            woven_open(h, b, zs, woven(y.r, y.addrs, true, e.ld.steps.len() as int, b, zs), y.r, y.addrs, x)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (b, m, s) = (fs[j], w.ls[j].acts.len() as int, old.slots[c]);
    let xs = w2.ls[j].acts.skip(m);
    let k = y.n - m;
    let (zs, us) = (xs.take(k), xs.skip(k));
    let e = s.q.h3s.conn.ld;
    let full = whole_of(run, units, i + 1)[j];
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == xs[v]);
    }
    assert forall|v: int| 0 <= v < us.len() implies !is_rec(#[trigger] us[v]) by {
        assert(us[v] == xs[k + v]);
    }
    // the life after the unit
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && grows(w.ls, w2.ls) && w2.ls.len() > j) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, i + 1);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, i + 1);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i + 1);
    crate::home_pto::lemma_view_rises(h, cfg, ls[j], new, w2, whole_of(run, units, i + 1), j);
    crate::home_full::lemma_rise_apart(h, Life { acts: full, ..ls[j] });
    // the life before it
    crate::home_rtt::lemma_stayed_back(h, old, u, new, w, w2, j, x);
    lemma_ending_before(h, cfg, ls, run, units, i, c, x);
    crate::home_cc::lemma_view_stayed(h, cfg, ls, run, units, i, c, x);
    assert(homed(e, 0) && unreset(e) && homebody(h, b, x)) by {
        reveal(stayed_by);
    }
    lemma_polls_home(e, y.r);
    assert(homebody(h, zs, x)) by {
        reveal(stayed);
        crate::home_unit::lemma_home_skip(h, w2.ls[j].acts, m, x);
        reveal(homebody);
        assert forall|v: int| 0 <= v < zs.len() implies home_act(h, #[trigger] zs[v], x) by {
            assert(zs[v] == xs[v]);
        }
    }
    crate::home_tally::lemma_hist_in(h, cfg, run, units, i + 1);
    lemma_ends_start(h, cfg, run, units, i, c, y);
    assert(tied(sents(y.r.steps), flights(h, b) + flights(h, zs), y.addrs)) by {
        reveal(starts_at);
    }
    lemma_ending_full(h, y.r, e, b, zs, y.addrs);
    lemma_open_holds(h, b, zs, y.r, e, y.addrs, full, us, x);
}

/// What `home_lasting::lemma_lasting_woven` asks of the steps up to the last open datagram.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ending_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            woven_open(h, b, zs, woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs), y.r, y.addrs, x)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, s) = (w.who[c], run[i].slots[c]);
            let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            let e = s.q.h3s.conn.ld;
            &&& starts_at(h, y.r, true, e.steps.len() as int, b, zs, y.addrs)
            &&& lasting_from(h, cfg, l, y.r, true, e.steps.len() as int, b, zs, x, y.r.steps.len() as int, e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m, s) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int, run[i].slots[c]);
    let zs = w2.ls[j].acts.skip(m).take(y.n - m);
    let e = s.q.h3s.conn.ld;
    let n = slot_at(s, chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, y.n - m);
    lemma_ending_quiet(h, cfg, ls, run, units, i, c, x, y);
    lemma_log_good(h, cfg, ls, run, units, i, c);
    lemma_ending_mad(h, cfg, ls, run, units, i, c, x);
    lemma_slot_from(h, cfg, l, s, n, b, zs, y.r, x);
    crate::home_tally::lemma_hist_in(h, cfg, run, units, i + 1);
    lemma_ends_start(h, cfg, run, units, i, c, y);
}

/// The two states of the slot, and what was sent between them.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            woven_open(h, b, zs, woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs), y.r, y.addrs, x)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, s) = (w.who[c], run[i].slots[c]);
            let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            let n = slot_at(s, chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, y.n - m);
            &&& quiet_on(s, n) && n.q.h3s.conn.ld == y.r && homed(y.r, 0)
            &&& n.q.h3s.conn.v_phase_spec() is Open
            &&& sync(h, cfg, l, b, s.q.h3s.conn.ld.now_state(), 0, x)
            &&& forall|v: int| 0 <= v < zs.len() ==> even_act(#[trigger] zs[v])
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let now = u->Transmit_now;
    let j = w.who[c];
    let (b, m) = (whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
    let k = y.n - m;
    let zs = w2.ls[j].acts.skip(m).take(k);
    lemma_ending_chain(h, cfg, run, units, i, c);
    lemma_ending_before(h, cfg, ls, run, units, i, c, x);
    let (chain, paths) = chain_of(old, c, now, new);
    lemma_ending_state(h, old, c, now, new, chain, paths, k);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < zs.len() implies even_act(#[trigger] zs[v]) by {
        assert(zs[v] == w2.ls[j].acts[m + v]);
    }
    assert(homed(y.r, 0)) by {
        reveal(stayed_by);
    }
}

/// The `max_ack_delay` loss recovery goes by is the one the acts name.
proof fn lemma_ending_mad(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            ack_tp_in(run[i].slots[c].q.log).mad == crate::master::their_mad(crate::master::tls(h, cfg, ls[j], whole_of(run, units, i)[j]).1)
        }),
{
    hide(server_ok_run);
    crate::home_fired::lemma_viewed(h, cfg, ls, run, units, i, c, x);
}

/// ... of the two states of the slot.
#[verifier::spinoff_prover]
proof fn lemma_slot_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, b: Seq<Act>, zs: Seq<Act>, r: LdRun, x: Addr)
    requires
        quiet_on(s, n),
        n.q.h3s.conn.ld == r,
        ld_ok(r),
        homed(r, 0),
        log_good(s.q),
        lasting_slot(h, cfg, l, b, s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
        ack_tp_in(s.q.log).mad == crate::master::their_mad(crate::master::tls(h, cfg, l, b).1),
        sync(h, cfg, l, b, s.q.h3s.conn.ld.now_state(), 0, x),
        forall|v: int| 0 <= v < zs.len() ==> even_act(#[trigger] zs[v]),
    ensures
        lasting_from(h, cfg, l, r, true, s.q.h3s.conn.ld.steps.len() as int, b, zs, x, r.steps.len() as int, s.q.h3s.conn.ld.now_state().v.rtt[0], ack_tp_in(s.q.log).mad),
{
    let e = s.q.h3s.conn.ld;
    let o = e.steps.len() as int;
    let mad = ack_tp_in(s.q.log).mad;
    assert(linked(b, e, o) && all_lasting(h, cfg, l, b) && floors(e) && named_got(e.now_state(), s.q.log)) by {
        reveal(lasting_slot);
    }
    lemma_good_ordered(s.q);
    assert(level(h, cfg, l, b, x, e.now_state().v.rtt[0], mad)) by {
        reveal(sync);
        reveal(level);
    }
    lemma_quiet_went(s, n);
    lemma_linked_on(b, e, r);
    assert(all_said(zs));
    reveal(lasting_from);
}

/// ... and declares no persistent congestion that it may not.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_lasting(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            woven_open(h, b, zs, woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs), y.r, y.addrs, x)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            all_lasting(h, cfg, ls[j], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m, s) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int, run[i].slots[c]);
    let zs = w2.ls[j].acts.skip(m).take(y.n - m);
    let e = s.q.h3s.conn.ld;
    lemma_ending_from(h, cfg, ls, run, units, i, c, x, y);
    lemma_lasting_woven(h, cfg, l, y.r, true, e.steps.len() as int, b, zs, y.addrs, x, y.r.steps.len() as int, e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad);
}

/// The life that a transmit ended declares no persistent congestion that it may not.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_lasting(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q),
    ensures
        all_lasting(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
    let xs = w2.ls[j].acts.skip(m);
    let y = lemma_ending_split(h, cfg, run, units, i, c);
    assert(all_lasting(h, cfg, l, b)) by {
        reveal(lasting_slot);
    }
    if y.n <= m {
        lemma_put_all_lasting(h, cfg, l, b, xs);
    } else {
        let k = y.n - m;
        let (zs, us) = (xs.take(k), xs.skip(k));
        let g = woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
        lemma_ending_stays(h, cfg, ls, run, units, i, c, x, y);
        lemma_ending_lasting(h, cfg, ls, run, units, i, c, x, y);
        lemma_put_all_lasting(h, cfg, l, g, us);
    }
}

/// The life that a transmit ended has its every act ruled right.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_right(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        all_right(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        all_right(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
    let xs = w2.ls[j].acts.skip(m);
    let y = lemma_ending_split(h, cfg, run, units, i, c);
    if y.n <= m {
        lemma_right_quits(h, cfg, l, b, xs);
    } else {
        let k = y.n - m;
        let (zs, us) = (xs.take(k), xs.skip(k));
        let g = woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
        lemma_ended_open(h, cfg, ls, run, units, i, c, x, y);
        assert forall|v: int| 0 <= v < us.len() implies quit_act(#[trigger] us[v]) by {
            assert(us[v] == xs[k + v]);
        }
        lemma_right_quits(h, cfg, l, g, us);
    }
}

/// ... and so has it up to the last open datagram.
#[verifier::spinoff_prover]
proof fn lemma_ended_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts, whole_of(run, units, i)[j]);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
            &&& whole_of(run, units, i + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, b, a.skip(m).take(y.n - m)), a.skip(m).skip(y.n - m))
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            all_right(h, cfg, ls[j], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
    let xs = w2.ls[j].acts.skip(m);
    let k = y.n - m;
    let (zs, us) = (xs.take(k), xs.skip(k));
    let g = woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
    lemma_ending_stays(h, cfg, ls, run, units, i, c, x, y);
    lemma_ended_ruled(h, cfg, ls, run, units, i, c, x, y);
    // no probe timeout: the whole life's are due
    lemma_unit_at(h, cfg, run, units, i);
    assert(j < w2.ls.len()) by {
        reveal(unit_at);
    }
    lemma_due_upto(h, cfg, ls, run, units, i + 1, j, x);
    assert forall|v: int| 0 <= v < us.len() implies !is_rec(#[trigger] us[v]) by {
        assert(us[v] == xs[k + v]);
        assert(xs[k + v] is Sent);
    }
    let full = whole_of(run, units, i + 1)[j];
    assert(all_due(h, cfg, l, g)) by {
        lemma_put_all_at(g, us);
        assert(all_due(h, cfg, l, full));
        reveal(all_due);
        assert forall|v: int| 0 <= v < g.len() implies ((#[trigger] g[v]) matches Act::Pto { k } ==> pto_due(h, cfg, l, g.take(v), k)) by {
            assert(g[v] == full.take(g.len() as int)[v]);
            assert(g.take(v) =~= full.take(v));
        }
    }
    lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
    assert(lasting_slot(h, cfg, l, b, run[i].slots[c].q));
    lemma_ending_lasting(h, cfg, ls, run, units, i, c, x, y);
    lemma_right_settled(h, cfg, l, g);
}

/// ... its rulings and verdicts.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_ruled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            woven_open(h, b, zs, woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs), y.r, y.addrs, x)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            let g = woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
            all_settled(h, cfg, ls[j], g) && settled(h, cfg, ls[j], g) && all_verdicts(h, cfg, ls[j], g)
        }),
{
    hide(server_ok_run);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (l, b, m) = (ls[j], fs[j], w.ls[j].acts.len() as int);
    let zs = w2.ls[j].acts.skip(m).take(y.n - m);
    let g = woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
    lemma_ending_home(h, cfg, ls, run, units, i, c, x, y);
    assert(rulings(h, cfg, l, x, g)) by {
        reveal(home_slot);
        reveal(sync);
    }
    assert(apart_all(pkts(h, g)) && homebody(h, g, x) && (g[0] is Opened || g[0] is Refused)) by {
        reveal(stayed_by);
        lemma_ending_before(h, cfg, ls, run, units, i, c, x);
        assert(g.take(b.len() as int)[0] == b[0]);
    }
    lemma_ended_live(h, cfg, ls, run, units, i, c, x);
    assert(opened_live(h, cfg, l, g)) by {
        reveal(opened_live);
        assert forall|v: int| 0 <= v < g.len() && (#[trigger] g[v]) is Opened implies !discarded(h, cfg, l, g.take(v), g[v]->Opened_p.kind) by {
            assert(v < b.len());
            assert(g.take(b.len() as int)[v] == b[v]);
            assert(g.take(v) =~= b.take(v));
            assert(b[v] == g[v] && b[v] is Opened);
        }
    }
    lemma_rulings_say(h, cfg, l, x, g);
}

/// The packets opened before the unit were under keys held.
#[verifier::spinoff_prover]
proof fn lemma_ended_live(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            opened_live(h, cfg, ls[j], whole_of(run, units, i)[j])
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
    let j = w.who[c];
    crate::home_tally::lemma_hist_in(h, cfg, run, units, i);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, i);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, i);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    assert(gone_told(run[i].slots[c].q)) by {
        crate::home_tally::lemma_tally_upto(h, cfg, ls, run, units, i);
        reveal(crate::home_tally::tally_at);
        reveal(crate::home_tally::tally_slot);
    }
    assert(w.ls[j].tp == ls[j].tp);
    crate::live_rx::lemma_view_live(h, cfg, ls[j], run[i], w, fs, c);
}

} // verus!
