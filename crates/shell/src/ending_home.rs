//! A transmit that ends its connection, up to its last datagram sent while open: what loss recovery did there is what it did of a connection still
//! open, so the life woven up to there holds what an open slot's does (`home_run::home_slot`); closes and nothing else follow.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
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
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::lone;
use crate::wrote::*;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::{lost_by, unfired};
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

/// What `chain_rec` finds after the connection's first state does not depend on where it began.
pub proof fn lemma_chain_rec_same(chain: Seq<SpecQuicServer>, addrs: Map<PathId, Addr>, m: int, x: Rec, m2: int, x2: Rec, i: int)
    ensures
        chain_rec(chain, addrs, m, x, i) == x || chain_rec(chain, addrs, m2, x2, i).r == chain_rec(chain, addrs, m, x, i).r,
    decreases i,
{
    if i > 0 {
        lemma_chain_rec_same(chain, addrs, m, x, m2, x2, i - 1);
    }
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
    lemma_quiet_slot(h, cfg, l, s, n, b, zs, true, old.last_now, x);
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
    // the datagrams it sent are those of its states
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
    lemma_ending_spaced(h, old, c, now, new, chain, paths, gs, k);
    assert(y.r.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    lemma_made_sent(h, cfg, l, y.r, y.addrs, e, b, zs, y.addrs);
}

/// The chain of the unit's states, from a connection with a history.
proof fn lemma_ending_chain(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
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
            &&& b.len() > 0 && given_too(h, cfg, l, b, e.now_state()) && owes_told(h, cfg, l, b, e.now_state())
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

} // verus!
