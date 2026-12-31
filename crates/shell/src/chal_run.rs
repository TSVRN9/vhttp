//! `chal_wait::chal_told` at every view of a run (row mm-rec-paths, a path's failure): beside `road_upto` and `rtts_upto`,
//! which it takes. A unit that sends nothing on a connection keeps it (`chal_kept`); a transmit from a view where the path the
//! acts are on has not failed keeps it (`chal_unit`). Open: a transmit where it has (`sends_settled`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_kept::{lemma_chal_fed, lemma_unit_fed};
use crate::chal_unit::{lemma_chal_transmit, starts};
use crate::chal_wait::chal_told;
use crate::chal_went::{sendish, settled_on, went};
use crate::gone_paths::rtt_as;
use crate::recs::recs_told;
use crate::judged_run::unit_at;
use crate::exact::*;
use crate::gone_paths::{open_one, rtts_at};
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::outs::sent_acts;
use crate::pathed::*;
use crate::road_upto::*;
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
use crate::ConnId;
use quic::datagram::PathId;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;

verus! {

/// At view `k` connection `c`'s challenges are waited as long as the statement waits for them.
#[verifier::opaque]
pub open spec fn chals_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    chal_told(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs)
}

/// Unit `k`, if a transmit, is from a view where the server is on the path the acts are on, and it has not failed.
#[verifier::opaque]
pub open spec fn sends_settled_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> bool {
    forall|c: ConnId|
        (#[trigger] open_one(run, units, k, c)) && (units[k] matches Unit::Transmit { slot, now } && slot == c) ==> {
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            road(run[k], c) == current_path(h, cfg, ls[j], a) && !path_failed(h, cfg, ls[j], a, current_path(h, cfg, ls[j], a))
        }
}

/// Open (row mm-rec-paths): so of every unit.
pub open spec fn sends_settled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int| 0 <= k < units.len() ==> #[trigger] sends_settled_at(h, cfg, ls, run, units, k)
}

/// A connection born in the unit has no challenge: none of its life's acts is a send.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_chal_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        !led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
    ensures
        ({
            let ps = run[k + 1].slots[c].q.h3s.conn.paths.paths;
            forall|q: PathId, s: int| ps.ever(q) && 0 <= s < tr(ps, q).len() ==> !((#[trigger] tr(ps, q)[s]) is Asked)
        }),
        // and it has sent nothing
        crate::amps::unsent_from(led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts, 0),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let w2 = crate::exact::acts_next(old, u, new, w);
    let j = g.who[c];
    crate::amps::lemma_amps_upto(h, cfg, run, units, k + 1);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::credit::lemma_step_of(h, cfg, run, units, k);
    assert(unit_ok(old, u, new) && world_ok(old, w)) by {
        reveal(crate::credit::step_of);
    }
    assert(g.who == w2.who && g.ls[j].acts == w2.ls[j].acts && 0 <= j < w2.ls.len()) by {
        reveal(led_next);
        crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
        assert(world_ok(new, g));
        reveal(world_ok);
        assert(g.who.dom().contains(c));
    }
    crate::shut::lemma_who(old, u, new, w, c);
    crate::numbers::lemma_unit_silent(old, u, new, w);
    let a = g.ls[j].acts;
    assert(crate::outs::sents(a) == Seq::<Seq<quic::datagram::SpecOutPacket>>::empty());
    lemma_no_sends(a);
    assert(frames_out(h, a) =~= frames_out(h, Seq::empty())) by {
        crate::amps::lemma_out_idle(h, Seq::empty(), a);
    }
    assert(crate::amps::slot_amp(h, new, g, c)) by {
        reveal(crate::amps::amps_told);
    }
    let ps = new.slots[c].q.h3s.conn.paths.paths;
    assert forall|q: PathId, s: int| ps.ever(q) && 0 <= s < tr(ps, q).len() implies !((#[trigger] tr(ps, q)[s]) is Asked) by {
        reveal(crate::amps::amp_told);
        assert(crate::amps::ev_at(h, a, new.slots[c].q.h3s.conn.rx_log, q, tr(ps, q)[s], new.slots[c].addrs));
        assert(frames_out(h, Seq::<Act>::empty()) =~= Seq::empty());
    }
}

proof fn lemma_no_sends(a: Seq<Act>)
    requires
        crate::outs::sents(a).len() == 0,
    ensures
        crate::amps::unsent_from(a, 0),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_no_sends(a.drop_last());
        assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Sent) by {
            if i < a.len() - 1 {
                assert(a.drop_last()[i] == a[i]);
            }
        }
    }
}

/// A unit that is no transmit of `c`'s.
#[verifier::spinoff_prover]
pub proof fn lemma_chals_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
        !(units[k] matches Unit::Transmit { slot, now } && slot == c),
        open_one(run, units, k, c) ==> chals_at(h, cfg, ls, run, units, k, c),
    ensures
        chals_at(h, cfg, ls, run, units, k + 1, c),
{
    reveal(chals_at);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = g.who[c];
    if w.who.contains_key(c) {
        assert(crate::paths_run::open_led(run, units, k + 1, c));
        crate::paths_run::lemma_was_open(h, cfg, run, units, k, c);
        assert(open_one(run, units, k, c) && run[k].slots.contains_key(c)) by {
            crate::wrote::lemma_led_heard(h, cfg, run, units, k);
            assert(world_ok(old, w));
            assert(w.who.dom().contains(c));
        }
        assert(run[k + 1].slots.contains_key(c)) by {
            crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
            assert(world_ok(new, g));
            assert(g.who.dom().contains(c));
        }
        crate::wrote::lemma_led_recs(h, cfg, run, units, k);
        assert(g.who[c] == w.who[c]) by {
            assert(crate::wrote::who_kept(w, g));
        }
        assert(0 <= j < w.ls.len()) by {
            crate::wrote::lemma_led_heard(h, cfg, run, units, k);
            assert(world_ok(old, w));
        }
        lemma_wholes_upto(h, cfg, run, units, k, k + 1);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        let (a, a2) = (whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j]);
        assert(j < whole_of(run, units, k).len()) by {
            reveal(wholes);
        }
        assert(a.is_prefix_of(a2));
        let (path, len) = lemma_unit_fed(h, cfg, run, units, k, c);
        lemma_chal_fed(h, cfg, ls[j], a, a2, old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, path, len, old.slots[c].addrs, new.slots[c].addrs);
    } else {
        lemma_chal_born(h, cfg, run, units, k, c);
        reveal(chal_told);
    }
}

/// The connection's peer `max_ack_delay` is the acts'. Opaque: beside a run, what TLS read by acts unfolds without end.
#[verifier::opaque]
pub closed spec fn mad_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: u64) -> bool {
    v == their_mad(tls(h, cfg, l, a).1)
}

/// The peer's `max_ack_delay` by the acts is the one the connection's log has (`gone_paths::lemma_slot_tls`, this alone).
#[verifier::spinoff_prover]
proof fn lemma_mad_run(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, v: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
        tps_as(led_of(run, units, k).0, ls),
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
        v == quictls::api_spec::qs_ran::ack_tp_in(run[k].slots[c].q.log).mad,
    ensures
        mad_by(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], v),
{
    reveal(mad_by);
    crate::gone_paths::lemma_slot_tls(h, cfg, run, units, ls, ls, k, c, led_of(run, units, k).0.who[c]);
}

/// `starts` from its parts.
#[verifier::spinoff_prover]
proof fn lemma_starts_make(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64)
    requires
        quic::conn::conn_ld_ok(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open ==> q.h3s.conn.now <= now,
        rtt_as(h, cfg, l, a, q.h3s.conn.ld.now_state(), m),
        m.contains_key(q.h3s.conn.paths.paths.active_spec()),
        m[q.h3s.conn.paths.paths.active_spec()] == current_path(h, cfg, l, a),
        mad_by(h, cfg, l, a, q.h3s.conn.v_peer_mad_spec()),
        chal_told(h, cfg, l, a, q.h3s.conn.paths.paths, m),
    ensures
        starts(h, cfg, l, a, q, m, now),
{
    reveal(mad_by);
    reveal(starts);
}

/// The first call of a transmit is of an open connection's slot: what it takes.
#[verifier::spinoff_prover]
proof fn lemma_chain_first(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.len() >= old.hist.len(),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quic::conn::conn_ld_ok(old.slots[c].q.h3s.conn),
        old.slots[c].q.h3s.conn.v_peer_mad_spec() == quictls::api_spec::qs_ran::ack_tp_in(old.slots[c].q.log).mad,
{
    let q = old.slots[c].q;
    assert(chain[0] == q);
    let k = new.hist.len() - old.hist.len();
    let p = if k > 0 { Some(paths[0]) } else { None };
    let bytes = if k > 0 { new.hist[old.hist.len() as int]->Sent_bytes } else { Seq::empty() };
    assert(transmit_step(q, now, chain[1], p, bytes)) by {
        if k > 0 {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, 0));
        }
    }
    reveal(transmit_step);
    reveal(quictls::api_spec::qs_gone::timer_told);
}

/// What a transmit's view says of the connection it is of, from the run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_starts_run(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k, c),
        sends_chain(run[k], c, now, run[k + 1], chain, paths),
        rtts_at(h, cfg, ls, run, units, k, c),
        road_view(h, cfg, ls, run, units, k, c),
        chals_at(h, cfg, ls, run, units, k, c),
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            road(run[k], c) == current_path(h, cfg, ls[j], a) && !path_failed(h, cfg, ls[j], a, current_path(h, cfg, ls[j], a))
        }),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            &&& starts(h, cfg, ls[j], a, run[k].slots[c].q, run[k].slots[c].addrs, now)
            &&& settled_on(h, cfg, ls[j], a, now, current_path(h, cfg, ls[j], a))
        }),
{
    let (old, new) = (run[k], run[k + 1]);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (a, l, q, m) = (whole_of(run, units, k)[j], ls[j], old.slots[c].q, old.slots[c].addrs);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, k);
    assert(unit_turn(old, units[k]) && world_ok(old, w) && recs_told(old, w)) by {
        reveal(crate::judged_run::unit_at);
    }
    assert(now == old.last_now);
    crate::resting::lemma_tps_back(h, cfg, run, units, ls, k, units.len() as int);
    assert(0 <= j < w.ls.len() && w.ls.len() <= ls.len() && old.slots.contains_key(c)) by {
        reveal(world_ok);
        reveal(crate::home_rtt::tps_as);
        assert(w.who.dom().contains(c));
    }
    assert(q.h3s.conn.v_phase_spec() is Open);
    assert(q.h3s.conn.now <= now) by {
        assert(crate::recs::conn_rec(old.hist, w.ls[j].acts, q.h3s.conn, m, old.last_now));
        reveal(crate::recs::conn_rec);
    }
    assert(new.hist.len() >= old.hist.len()) by {
        reveal(crate::judged_run::unit_at);
    }
    lemma_chain_first(old, c, now, new, chain, paths);
    lemma_mad_run(h, cfg, ls, run, units, k, c, q.h3s.conn.v_peer_mad_spec());
    assert(rtt_as(h, cfg, l, a, q.h3s.conn.ld.now_state(), m)) by {
        reveal(rtts_at);
    }
    assert(chal_told(h, cfg, l, a, q.h3s.conn.paths.paths, m)) by {
        reveal(chals_at);
    }
    let act = q.h3s.conn.paths.paths.active_spec();
    assert(m.contains_key(act) && m[act] == current_path(h, cfg, l, a));
    lemma_starts_make(h, cfg, l, a, q, m, now);
    lemma_seen_time(h, cfg, run, units, k, c);
}

/// The unit's sends, as the led life has them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_parts(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, w2: World, chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>, j: int)
    requires
        world_ok(old, w),
        sent_ok(old, c, now, new),
        sends_chain(old, c, now, new, chain, paths),
        w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len(),
        old.slots.contains_key(c),
        w2 == acts_next(old, Unit::Transmit { slot: c, now }, new, w),
    ensures
        ({
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& xs.len() == new.hist.len() - old.hist.len()
            &&& forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
                == chain[v + 1].h3s.conn.v_out_log().last().packets
        }),
{
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let u = Unit::Transmit { slot: c, now };
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let zs = sent_acts(n, old.slots[c].q, new.slots[c].q, k, gs);
    let a = w.ls[j].acts;
    let b = w2.ls[j].acts;
    assert(b == a + zs) by {
        reveal(acts_next);
        reveal(moved_next);
        assert(old.slots.dom().contains(c));
    }
    let xs = b.skip(a.len() as int);
    assert(xs =~= zs);
    let m = old.slots[c].q.h3s.conn.v_out_log().len() as int;
    let last = new.slots[c].q;
    assert(chain[k + 1] == last);
    assert(chain[k].h3s.conn.v_out_log() == last.h3s.conn.v_out_log()) by {
        if !(k > 0 && chain[k + 1] == chain[k]) {
            quictls::qsg::sends::lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        }
    }
    crate::outs::lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, k);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == n + v && xs[v]->Sent_ps
        == chain[v + 1].h3s.conn.v_out_log().last().packets by {
        crate::outs::lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, v + 1);
        crate::idled::lemma_chain_later(new.hist, n, old.slots[c], now, paths, chain, k, v + 1, k);
        let (x, y) = (chain[v + 1].h3s.conn.v_out_log(), last.h3s.conn.v_out_log());
        assert(x[m + v] == y.take(x.len() as int)[m + v]);
    }
}

/// The acts that the unit leaves connection `c`'s life keep its challenges waited.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_acts_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, g: World,
    fs: Seq<Seq<Act>>, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        unit_at(h, old, Unit::Transmit { slot: c, now }, new, w, g),
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c),
        w.who.contains_key(c) && g.who.contains_key(c) && g.who[c] == w.who[c] && 0 <= w.who[c] < w.ls.len() && w.who[c] < fs.len(),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let j = w.who[c];
            let xs = g.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& xs.len() == new.hist.len() - old.hist.len()
            &&& forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
                == chain[v + 1].h3s.conn.v_out_log().last().packets
        }),
        starts(h, cfg, l, fs[w.who[c]], old.slots[c].q, old.slots[c].addrs, now),
        settled_on(h, cfg, l, fs[w.who[c]], now, current_path(h, cfg, l, fs[w.who[c]])),
    ensures
        chal_told(h, cfg, l, whole_next(old, Unit::Transmit { slot: c, now }, new, w, g, fs)[w.who[c]], new.slots[c].q.h3s.conn.paths.paths, new.slots[c].addrs),
        whole_next(old, Unit::Transmit { slot: c, now }, new, w, g, fs)[w.who[c]] == woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, true,
            old.slots[c].q.h3s.conn.ld.steps.len() as int, fs[w.who[c]], g.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let u = Unit::Transmit { slot: c, now };
    let j = w.who[c];
    let xs = g.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(new.hist.is_prefix_of(h)) by {
        reveal(crate::judged_run::unit_at);
    }
    let (b, r) = (fs[j], new.slots[c].q.h3s.conn.ld);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    lemma_chal_transmit(h, cfg, l, b, old, c, now, new, chain, paths, xs, r, o);
    let a = woven(r, new.slots[c].addrs, true, o, b, xs);
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, g, fs, c);
    let f = whole_next(old, u, new, w, g, fs)[j];
    assert(f == whole_next(old, u, new, w, g, fs)[j]);
    assert(f == a) by {
        if on_road(old, new, c) {
            lemma_last_opened(a, b.len() as int);
            assert(last_opened(a, b.len() as int) == 0) by {
                if last_opened(a, b.len() as int) != 0 {
                    assert(sendish(h, a[last_opened(a, b.len() as int) - 1], now));
                }
            }
            reveal(pathed);
        }
    }
}

/// A transmit of `c`'s: the slot it is of, and its life, led before the unit and after it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64) -> (j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k + 1, c),
    ensures
        ({
            let (old, u, new) = (run[k], units[k], run[k + 1]);
            let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
            &&& unit_at(h, old, u, new, w, g)
            &&& world_ok(old, w) && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(new.hist)
            &&& sent_ok(old, c, now, new)
            &&& open_one(run, units, k, c)
            &&& old.slots.contains_key(c)
            &&& w.who.contains_key(c) && g.who.contains_key(c) && w.who[c] == j && g.who[c] == j
            &&& 0 <= j < w.ls.len() && j < whole_of(run, units, k).len()
            &&& g.ls[j].acts == acts_next(old, u, new, w).ls[j].acts
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, k);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && world_ok(new, g) && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(new.hist)) by {
        reveal(crate::judged_run::unit_at);
    }
    assert(sent_ok(old, c, now, new));
    assert(w.who.contains_key(c) && old.slots.contains_key(c)) by {
        assert(old.slots.contains_key(c));
        assert(old.slots.dom().contains(c));
        reveal(world_ok);
    }
    assert(crate::paths_run::open_led(run, units, k + 1, c));
    crate::paths_run::lemma_was_open(h, cfg, run, units, k, c);
    assert(open_one(run, units, k, c));
    let j = w.who[c];
    crate::wrote::lemma_led_recs(h, cfg, run, units, k);
    assert(g.who.contains_key(c));
    assert(g.who[c] == w.who[c]) by {
        assert(crate::wrote::who_kept(w, g));
    }
    let w2 = acts_next(old, u, new, w);
    assert(g.ls[j].acts == w2.ls[j].acts && 0 <= j < w.ls.len()) by {
        reveal(led_next);
        reveal(world_ok);
        assert(w.who.dom().contains(c));
    }
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(j < whole_of(run, units, k).len()) by {
        reveal(wholes);
    }
    j
}

/// ... from the view's facts: the sends, and what the led life gets of them.
#[verifier::spinoff_prover]
proof fn lemma_chals_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64, j: int,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        ({
            let (old, u, new) = (run[k], units[k], run[k + 1]);
            let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
            &&& unit_at(h, old, u, new, w, g)
            &&& world_ok(old, w)
            &&& sent_ok(old, c, now, new)
            &&& old.hist.is_prefix_of(new.hist)
            &&& old.slots.contains_key(c)
            &&& new.slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& w.who.contains_key(c) && g.who.contains_key(c) && w.who[c] == j && g.who[c] == j
            &&& 0 <= j < w.ls.len() && j < whole_of(run, units, k).len()
            &&& g.ls[j].acts == acts_next(old, u, new, w).ls[j].acts
        }),
        sends_chain(run[k], c, now, run[k + 1], chain, paths),
        starts(h, cfg, l, whole_of(run, units, k)[j], run[k].slots[c].q, run[k].slots[c].addrs, now),
        settled_on(h, cfg, l, whole_of(run, units, k)[j], now, current_path(h, cfg, l, whole_of(run, units, k)[j])),
    ensures
        chal_told(h, cfg, l, whole_of(run, units, k + 1)[j], run[k + 1].slots[c].q.h3s.conn.paths.paths, run[k + 1].slots[c].addrs),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let w2 = acts_next(old, u, new, w);
    lemma_sent_parts(h, old, c, now, new, w, w2, chain, paths, j);
    let fs = whole_of(run, units, k);
    lemma_sent_acts_told(h, cfg, l, old, c, now, new, w, g, fs, chain, paths);
    assert(whole_of(run, units, k + 1) == whole_next(old, u, new, w, g, fs));
}

/// A transmit of `c`'s, from a view where the server is on the path the acts are on and it has not failed.
#[verifier::spinoff_prover]
pub proof fn lemma_chals_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, k + 1, c),
        sends_settled_at(h, cfg, ls, run, units, k),
        open_one(run, units, k, c) ==> rtts_at(h, cfg, ls, run, units, k, c) && road_view(h, cfg, ls, run, units, k, c) && chals_at(h, cfg, ls, run, units, k, c),
    ensures
        chals_at(h, cfg, ls, run, units, k + 1, c),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, g) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = lemma_sent_led(h, cfg, run, units, k, c, now);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    assert({
        let a = whole_of(run, units, k)[j];
        road(run[k], c) == current_path(h, cfg, ls[j], a) && !path_failed(h, cfg, ls[j], a, current_path(h, cfg, ls[j], a))
    }) by {
        reveal(sends_settled_at);
    }
    lemma_starts_run(h, cfg, ls, run, units, k, c, now, chain, paths);
    assert(new.slots[c].q.h3s.conn.v_phase_spec() is Open);
    lemma_chals_after(h, cfg, ls[j], run, units, k, c, now, j, chain, paths);
    assert(chals_at(h, cfg, ls, run, units, k + 1, c)) by {
        reveal(chals_at);
    }
}

/// At every view up to `m`, from the road and the round trips there.
#[verifier::opaque]
pub open spec fn chals_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_one(run, units, k, c) ==> chals_at(h, cfg, ls, run, units, k, c)
}

/// One view on, from the views before: for a joint induction with the road step, which takes these.
#[verifier::spinoff_prover]
pub proof fn lemma_chals_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        sends_settled_at(h, cfg, ls, run, units, m),
        road_upto(h, cfg, ls, run, units, m),
        rtts_upto(h, cfg, ls, run, units, m),
        chals_upto(h, cfg, ls, run, units, m),
    ensures
        chals_upto(h, cfg, ls, run, units, m + 1),
{
    hide(server_ok_run);
    reveal(chals_upto);
    assert forall|k: int, c: ConnId| 0 <= k <= m + 1 && #[trigger] open_one(run, units, k, c) implies chals_at(h, cfg, ls, run, units, k, c) by {
        if k == m + 1 {
            assert(open_one(run, units, m, c) ==> chals_at(h, cfg, ls, run, units, m, c));
            if units[m] matches Unit::Transmit { slot, now } && slot == c {
                assert(open_one(run, units, m, c) ==> rtts_at(h, cfg, ls, run, units, m, c) && road_view(h, cfg, ls, run, units, m, c)) by {
                    reveal(rtts_upto);
                    reveal(road_upto);
                }
                lemma_chals_sent(h, cfg, ls, run, units, m, c, units[m]->Transmit_now);
            } else {
                lemma_chals_kept(h, cfg, ls, run, units, m, c);
            }
        }
    }
}

/// At the first view, where no connection is open.
pub proof fn lemma_chals_first(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    ensures
        chals_upto(h, cfg, ls, run, units, 0),
{
    reveal(chals_upto);
    assert forall|k: int, c: ConnId| 0 <= k <= 0 && #[trigger] open_one(run, units, k, c) implies chals_at(h, cfg, ls, run, units, k, c) by {
        lemma_no_slot(h, cfg, run, units, c);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_chals_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        sends_settled(h, cfg, ls, run, units),
        road_upto(h, cfg, ls, run, units, m),
        rtts_upto(h, cfg, ls, run, units, m),
        0 <= m <= units.len(),
    ensures
        chals_upto(h, cfg, ls, run, units, m),
    decreases m,
{
    hide(server_ok_run);
    if m == 0 {
        lemma_chals_first(h, cfg, ls, run, units);
    } else {
        assert(road_upto(h, cfg, ls, run, units, m - 1) && rtts_upto(h, cfg, ls, run, units, m - 1)) by {
            reveal(road_upto);
            reveal(rtts_upto);
        }
        lemma_chals_upto(h, cfg, ls, run, units, m - 1);
        assert(sends_settled_at(h, cfg, ls, run, units, m - 1));
        lemma_chals_step(h, cfg, ls, run, units, m - 1);
    }
}

/// No connection is open at the first view.
proof fn lemma_no_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId)
    ensures
        !open_one(run, units, 0, c),
{
}

} // verus!
