//! An address that a path of the slot's table validated is `master::validated` by the acts of its life, at every view
//! (`lemma_paths_valid`): however often the client moved (row mm-rec-paths, docs/areas/cl-recpaths.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, lemma_more_acts, lemma_path_valid, lemma_since_all, lemma_unit_still, no_drop,
    slot_amp, slot_still};
use crate::blind::lemma_blind_valid;
use crate::exact::led_of;
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::lives::*;
use crate::master::*;
use crate::slot_paths::{lemma_slots_on_paths, slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::amp::{amp_ok, validated_in, AmpEv};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, trs_lawful};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::lemma_conn_paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::run_may;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::tp_for;
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::frame::SpecFrame;
use quic::route::SpecRoute;
use quic::datagram::PathId;
use quic::route::ConnId;

verus! {

/// The frames that a life received stay, as it does more.
proof fn lemma_in_prefix(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        frames_in(h, a).is_prefix_of(frames_in(h, b)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(a.is_prefix_of(b.drop_last())) by {
            assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_in_prefix(h, a, b.drop_last());
    }
}

/// An address validated stays so, in a life that forgets no path.
proof fn lemma_validated_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        a.is_prefix_of(b),
        no_drop(b),
        validated(h, a, to),
    ensures
        validated(h, b, to),
{
    assert(no_drop(a)) by {
        assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Dropped) by {
            assert(a[i] == b[i]);
        }
    }
    lemma_since_all(a, to);
    lemma_since_all(b, to);
    if answered_in(h, a, to) {
        let (i, j) = choose|i: int, j: int| #![trigger frames_out(h, a)[i], frames_in(h, a)[j]]
            0 <= i < frames_out(h, a).len() && 0 <= j < frames_in(h, a).len() && frames_out(h, a)[i].peer == to && (frames_out(h, a)[i].f matches SpecFrame::PathChallenge(x)
                && frames_in(h, a)[j].f == SpecFrame::PathResponse(x));
        let x = frames_out(h, a)[i].f->PathChallenge_0;
        lemma_more_acts(h, a, b, to);
        assert(crate::amps::asked_to(h, a, x, to));
        let u = choose|u: int| 0 <= u < frames_out(h, b).len() && (#[trigger] frames_out(h, b)[u]).peer == to && frames_out(h, b)[u].f
            == SpecFrame::PathChallenge(x);
        lemma_in_prefix(h, a, b);
        assert(frames_in(h, b)[j] == frames_in(h, a)[j]);
        assert(answered_in(h, b, to));
    } else {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
            && ev_peer(h[at]) == to);
        assert(b[i] == a[i]);
    }
}

/// A step that took no packet validated no path.
proof fn lemma_still_trace(a: SpecConn, b: SpecConn, p: PathId)
    requires
        conn_fed(a, b, None, 0),
        validated_in(tr(b.paths.paths, p)),
    ensures
        validated_in(tr(a.paths.paths, p)),
{
    reveal(conn_fed);
    let (x, y) = (tr(a.paths.paths, p), tr(b.paths.paths, p));
    assert(tr_grew(x, y));
    if b.rx_log.len() > a.rx_log.len() {
        assert(None == Some(b.rx_log[a.rx_log.len() as int].path));
    }
    assert(b.rx_log.skip(a.rx_log.len() as int).len() == 0);
    lemma_quiet_tail(x, y);
}

/// A history that went on by no validation says of it what it did.
proof fn lemma_quiet_tail(x: Seq<AmpEv>, y: Seq<AmpEv>)
    requires
        tr_grew(x, y),
        validated_in(y),
        forall|i: int| x.len() <= i < y.len() ==> !((#[trigger] y[i]) is Validated) && !(y[i] is Answered),
    ensures
        validated_in(x),
    decreases y.len(),
{
    if y.len() == x.len() {
        assert(x =~= y) by {
            assert forall|i: int| 0 <= i < x.len() implies x[i] == #[trigger] y[i] by {}
        }
    } else {
        let d = y.drop_last();
        assert(!(y[y.len() - 1] is Validated) && !(y[y.len() - 1] is Answered));
        assert forall|i: int| x.len() <= i < d.len() implies !((#[trigger] d[i]) is Validated) && !(d[i] is Answered) by {
            assert(d[i] == y[i]);
        }
        assert(tr_grew(x, d)) by {
            assert forall|i: int| 0 <= i < x.len() implies #[trigger] d[i] == x[i] by {
                assert(y[i] == x[i]);
            }
        }
        lemma_quiet_tail(x, d);
    }
}

/// After a unit, a slot's connection is one whose path table keeps its invariant, or the unit took no packet on it.
#[verifier::spinoff_prover]
proof fn lemma_unit_lawful(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
    ensures
        trs_lawful(new.slots[c].q.h3s.conn) || (old.slots.contains_key(c) && slot_still(old, new, c)),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            match shell_route(old, d, from) {
                SpecRoute::Existing(e) if old.slots.contains_key(e) && delivered(old, e, d, from, now, rnd, new) => {
                    if c == e {
                        reveal(receive_step);
                    } else {
                        assert(new.slots[c] == old.slots[c]);
                        crate::amps::lemma_same_still(old, new, c);
                    }
                },
                SpecRoute::NewInitial if !old.slots.contains_key(c) => {
                    assert(initial_ok(old, d, from, now, rnd, new));
                    assert(accepted(old, d, from, now, rnd, new));
                    let r = rand_keyed(rnd, old.cfg.reset_key);
                    let (e, tp, ev) = choose|e: ConnId, tp: quic::tp::TransportParams, ev: Seq<quic::h3s_event::AppEvent>|
                        new.slots.contains_key(e) && !old.slots.contains_key(e) && tp_for(tp, old.cfg.params, token_od(old, d, from, now))
                            && #[trigger] accepted_ok(d, 0, now, r, tp, Some(new.slots[e].q), ev)
                            && new.slots[e].q.tls.cfg == old.cfg.chains && new.slots[e].addrs == Map::empty().insert(0, from) && new.slots[e].started == now
                            && units_frame(old, new, Some(e));
                    assert(c == e);
                    reveal(accepted_ok);
                },
                _ => {
                    lemma_unit_still(old, u, new, c);
                },
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if c == slot {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
                let k = new.hist.len() - old.hist.len();
                if k > 0 && chain[k + 1] == chain[k] {
                    assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k - 1));
                }
                reveal(transmit_step);
            } else {
                assert(new.slots[c] == old.slots[c]);
                crate::amps::lemma_same_still(old, new, c);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<quic::h3s_event::AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e)) && new.hist == old.hist;
            if c == e {
                reveal(pump_step);
            } else {
                assert(new.slots[c] == old.slots[c]);
                crate::amps::lemma_same_still(old, new, c);
            }
        },
        _ => {
            lemma_unit_still(old, u, new, c);
        },
    }
}

/// Each path that the history of slot `c`'s path table validated has its address validated by the life's acts.
pub open spec fn valid_told(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId) -> bool {
    forall|p: PathId| #[trigger] s.slots[c].addrs.contains_key(p) && validated_in(tr(s.slots[c].q.h3s.conn.paths.paths, p)) ==> validated(h, w.ls[w.who[c]].acts,
        s.slots[c].addrs[p])
}

/// ... where the path table keeps its invariant: each answer is to a challenge that was asked.
proof fn lemma_valid_lawful(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        slot_amp(h, s, w, c),
        trs_lawful(s.slots[c].q.h3s.conn),
    ensures
        valid_told(h, s, w, c),
{
    let (q, m, j) = (s.slots[c].q, s.slots[c].addrs, w.who[c]);
    assert forall|p: PathId| #[trigger] m.contains_key(p) && validated_in(tr(q.h3s.conn.paths.paths, p)) implies validated(h, w.ls[j].acts, m[p]) by {
        let t = tr(q.h3s.conn.paths.paths, p);
        reveal(trs_lawful);
        assert(amp_ok(tr(q.h3s.conn.paths.paths, p)) && run_may(tr(q.h3s.conn.paths.paths, p)));
        lemma_path_valid(h, w.owner, j, s.hist.len() as int, w.ls[j].acts, q, m, p, t);
    }
}

/// ... and as a step that took no packet leaves it.
proof fn lemma_valid_still(h: Seq<Ev>, old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        valid_told(h, old, w, c),
        slot_still(old, new, c),
        w.ls[w.who[c]].acts.is_prefix_of(w2.ls[w2.who[c]].acts),
        no_drop(w2.ls[w2.who[c]].acts),
    ensures
        valid_told(h, new, w2, c),
{
    let (a, b, m) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, new.slots[c].addrs);
    assert forall|p: PathId| #[trigger] m.contains_key(p) && validated_in(tr(b.paths.paths, p)) implies validated(h, w2.ls[w2.who[c]].acts, m[p]) by {
        assert(old.slots[c].addrs.contains_key(p));
        lemma_still_trace(a, b, p);
        assert(validated(h, w.ls[w.who[c]].acts, old.slots[c].addrs[p]));
        lemma_validated_more(h, w.ls[w.who[c]].acts, w2.ls[w2.who[c]].acts, m[p]);
    }
}

/// One unit: what was told of the slot before it is told after it.
#[verifier::spinoff_prover]
proof fn lemma_valid_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i + 1].slots.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots.contains_key(c) && led_of(run, units, i).0.who.contains_key(c) ==> valid_told(h, run[i], led_of(run, units, i).0, c),
    ensures
        valid_told(h, run[i + 1], led_of(run, units, i + 1).0, c),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_amps_upto(h, cfg, run, units, i + 1);
    assert(slot_amp(h, run[i + 1], w2, c)) by {
        reveal(amps_told);
    }
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(run[i], units[i], run[i + 1]) && world_ok(run[i], w)) by {
        reveal(unit_at);
    }
    lemma_unit_lawful(run[i], units[i], run[i + 1], c);
    if trs_lawful(run[i + 1].slots[c].q.h3s.conn) {
        lemma_valid_lawful(h, run[i + 1], w2, c);
    } else {
        assert(run[i].slots.dom().contains(c));
        assert(w.who.dom().contains(c));
        assert(w.who.contains_key(c));
        crate::home_rtt::lemma_same_who(h, run[i], units[i], run[i + 1], w, w2, c);
        assert(life_grows(w.ls[w.who[c]], w2.ls[w.who[c]])) by {
            reveal(unit_at);
        }
        assert(no_drop(w2.ls[w2.who[c]].acts)) by {
            reveal(amp_told);
        }
        lemma_valid_still(h, run[i], run[i + 1], w, w2, c);
    }
}

/// At every view, by the acts that the life had then.
#[verifier::spinoff_prover]
proof fn lemma_valid_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        valid_told(h, run[k], led_of(run, units, k).0, c),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    } else {
        let i = k - 1;
        if run[i].slots.contains_key(c) && led_of(run, units, i).0.who.contains_key(c) {
            lemma_valid_upto(h, cfg, run, units, i, c);
        }
        lemma_valid_step(h, cfg, run, units, i, c);
    }
}

/// At view `k`: each path of slot `c`'s table that is validated, or was, has its address `master::validated` by the whole acts
/// of its life (no overflow premise: that a list of abandoned challenges lost an answer only lessens what the server validated).
#[verifier::spinoff_prover]
pub proof fn lemma_paths_valid(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let (a, ps, m) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs);
            forall|p: PathId| #[trigger] m.contains_key(p) && validated_in(tr(ps, p)) ==> validated(h, a, m[p])
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    if k == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty());
    }
    let j = w.who[c];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_valid_upto(h, cfg, run, units, k, c);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_unit_at(h, cfg, run, units, k - 1);
    assert(world_ok(run[k], w)) by {
        reveal(unit_at);
    }
    let fs = whole_of(run, units, k);
    assert(0 <= j < w.ls.len() && strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    let (ps, m) = (run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs);
    assert forall|p: PathId| #[trigger] m.contains_key(p) && validated_in(tr(ps, p)) implies validated(h, fs[j], m[p]) by {
            lemma_blind_valid(h, w.ls[j].acts, fs[j], m[p]);
    }
}

} // verus!
