//! An address that a path of the slot's table validated is `master::validated` by the acts of its life, at every view
//! (`lemma_paths_valid`): however often the client moved (row mm-rec-paths, docs/areas/cl-recpaths.md). And the converse
//! (`lemma_paths_same`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, lemma_more_acts, lemma_path_valid, lemma_since_all, lemma_unit_still, no_drop,
    slot_amp, slot_still};
use crate::blind::lemma_blind_valid;
use crate::exact::led_of;
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::lives::*;
use crate::heard_step::heard_ok;
use crate::roads::{open_slot, opened_on};
use crate::slot_paths::addrs_apart;
use quic::path::Paths;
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
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quic::frame::SpecFrame;
use quic::route::SpecRoute;
use quic::datagram::PathId;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{got_resp, hs_validated, takes_fed};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::paths_sent;
use crate::amps::{hs_from, is_hs_from};
use crate::asks::asks_told;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::stash_on_path;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::stash_path;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use crate::echoes::hits;

verus! {

/// The frames that a life received stay, as it does more.
pub proof fn lemma_in_prefix(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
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
pub(crate) proof fn lemma_validated_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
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
    lemma_since_all(h, a, to);
    lemma_since_all(h, b, to);
    if answered_in(h, a, to, false) {
        crate::counted::lemma_answered_more(h, a, b, to, false);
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
pub(crate) proof fn lemma_unit_lawful(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
    ensures
        trs_lawful(new.slots[c].q.h3s.conn) || (old.slots.contains_key(c) && slot_still(old, new, c)),
        // a transmit or a backlog step that did not keep it did not touch the slot
        u is Transmit || u is Pump ==> trs_lawful(new.slots[c].q.h3s.conn) || new.slots[c] == old.slots[c],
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
        lemma_path_valid(h, w.owner, j, s.hist.len() as int, w.ls[j].acts, q, m, p);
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

// ---- The converse.

/// `run_ok`, apart from the rest of `server_ok_run`: revealed among a slot's terms, that sends Z3 into a matching loop.
proof fn lemma_of_server(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run_ok(h, cfg, run, units),
{
}


/// A path of slot `s`'s table with the address `to` is validated.
pub open spec fn path_told(s: SpecServer, c: ConnId, to: Addr) -> bool {
    exists|p: PathId| #[trigger] s.slots[c].addrs.contains_key(p) && s.slots[c].addrs[p] == to && validated_in(tr(s.slots[c].q.h3s.conn.paths.paths, p))
}

/// Over unit `i`, the acts of slot `c`'s life came to validate `to`, and not by a Handshake packet: by a PATH_RESPONSE.
pub open spec fn newly_answered(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, to: Addr) -> bool {
    let j = led_of(run, units, i + 1).0.who[c];
    let (a, b) = (whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j]);
    &&& run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c)
    &&& !validated(h, a, to) && validated(h, b, to) && !hs_from(h, b, to)
}

/// ... and the path for `to` had the challenge: it is validated, or a PATH_RESPONSE that unit `i` logged has data that the path
/// still answers for (`path::takes`), of which it was the sole taker (`path::sole_taker`).
pub open spec fn holds_answer(old: SpecServer, new: SpecServer, c: ConnId, to: Addr) -> bool {
    let (a, s) = (old.slots[c].q.h3s.conn, new.slots[c]);
    let b = s.q.h3s.conn;
    exists|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == to && (validated_in(tr(b.paths.paths, p)) || exists|d: [u8; 8]|
        b.paths.paths.has(p) && #[trigger] quic::path::takes(b.paths.paths.path(p), d) && got_resp(a, b, d) && quic::path::sole_taker(a.paths.paths, p, d))
}

/// What a step does to the connection of slot `c`: each path's history goes on; nothing reopens; and what it logged, it did as
/// `takes_fed` says.
pub open spec fn grew(a: SpecConn, b: SpecConn) -> bool {
    &&& forall|p: PathId| tr_grew(tr(a.paths.paths, p), #[trigger] tr(b.paths.paths, p))
    &&& b.v_phase_spec() is Open ==> a.v_phase_spec() is Open && (b.rx_log == a.rx_log || takes_fed(a, b))
}

proof fn lemma_grew_fed(a: SpecConn, b: SpecConn, path: Option<PathId>, n: nat)
    requires
        conn_fed(a, b, path, n),
    ensures
        grew(a, b),
{
    reveal(conn_fed);
    assert(b.v_phase_spec() is Open ==> a.v_phase_spec() is Open) by {
        reveal(quic::api_spec::echoes::echoes_fed);
    }
}

/// One `transmit_step`.
#[verifier::spinoff_prover]
proof fn lemma_grew_sent(q0: SpecQuicServer, now: u64, q1: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(q0, now, q1, p, out),
    ensures
        grew(q0.h3s.conn, q1.h3s.conn),
        q1.h3s.conn.rx_log == q0.h3s.conn.rx_log,
{
    let r = quictls::qsg::feds::lemma_feds_transmit(q0, now, q1, p, out);
    let (a, m, b, dg) = (q0.h3s.conn, r.0, q1.h3s.conn, r.1);
    assert(quictls::qsg::feds::feds_polled(q0, m, q1, dg));
    lemma_grew_fed(a, m, None, 0);
    reveal(conn_fed);
    assert(m.rx_log =~= a.rx_log) by {
        if m.rx_log.len() > a.rx_log.len() {
            assert(None == Some(m.rx_log[a.rx_log.len() as int].path));
        }
        assert(m.rx_log.take(a.rx_log.len() as int) =~= m.rx_log);
    }
    assert forall|i: PathId| tr_grew(tr(a.paths.paths, i), #[trigger] tr(b.paths.paths, i)) by {
        assert(tr_grew(tr(a.paths.paths, i), tr(m.paths.paths, i)));
        assert(tr_grew(tr(m.paths.paths, i), tr(b.paths.paths, i))) by {
            reveal(paths_sent);
            reveal(quic::api_spec::path_heard::tr_same);
        }
        assert forall|k: int| 0 <= k < tr(a.paths.paths, i).len() implies #[trigger] tr(b.paths.paths, i)[k] == tr(a.paths.paths, i)[k] by {
            assert(tr(m.paths.paths, i)[k] == tr(a.paths.paths, i)[k]);
        }
    }
}

/// The states a `transmit` passed through.
proof fn lemma_grew_chain(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= i < chain.len(),
    ensures
        grew(chain[0].h3s.conn, chain[i].h3s.conn),
        chain[i].h3s.conn.rx_log == chain[0].h3s.conn.rx_log,
    decreases i,
{
    if i > 0 {
        lemma_grew_chain(old, c, now, new, chain, paths, i - 1);
        let k = new.hist.len() - old.hist.len();
        let (x, y, z) = (chain[0].h3s.conn, chain[i - 1].h3s.conn, chain[i].h3s.conn);
        if chain[i] != chain[i - 1] {
            if i - 1 < k {
                assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
                let e = new.hist[old.hist.len() as int + i - 1];
                lemma_grew_sent(chain[i - 1], now, chain[i], Some(paths[i - 1]), e->Sent_bytes);
            } else {
                lemma_grew_sent(chain[i - 1], now, chain[i], None, Seq::empty());
            }
            assert forall|p: PathId| tr_grew(tr(x.paths.paths, p), #[trigger] tr(z.paths.paths, p)) by {
                assert(tr_grew(tr(x.paths.paths, p), tr(y.paths.paths, p)));
                assert(tr_grew(tr(y.paths.paths, p), tr(z.paths.paths, p)));
                assert forall|m: int| 0 <= m < tr(x.paths.paths, p).len() implies #[trigger] tr(z.paths.paths, p)[m] == tr(x.paths.paths, p)[m] by {
                    assert(tr(y.paths.paths, p)[m] == tr(x.paths.paths, p)[m]);
                }
            }
        }
    }
}

/// What a unit is to do for slot `c`'s connection.
pub open spec fn unit_did(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    &&& grew(a, b)
    &&& b.rx_log != a.rx_log ==> trs_lawful(b) && (b.v_phase_spec() is Open ==> hs_validated(b))
}

/// A slot left as it was, or by a step that took no packet.
proof fn lemma_did_still(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        slot_still(old, new, c),
    ensures
        unit_did(old, new, c),
{
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    lemma_grew_fed(a, b, None, 0);
    lemma_fed_silent(a, b);
}

/// A datagram for the slot.
#[verifier::spinoff_prover]
proof fn lemma_did_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        delivered(old, c, d, from, now, rnd, new),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        unit_did(old, new, c),
{
    let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    assert(trs_lawful(q2.h3s.conn) && (q2.h3s.conn.v_phase_spec() is Open ==> hs_validated(q2.h3s.conn))) by {
        reveal(receive_step);
    }
    quictls::qsg::feds::lemma_feds_receive(q, d, path, now, rnd, q2, ev);
    lemma_grew_fed(q.h3s.conn, q2.h3s.conn, Some(path), d.len());
}

/// The backlog's datagram.
#[verifier::spinoff_prover]
proof fn lemma_did_pump(old: SpecServer, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId, ev: Seq<quic::h3s_event::AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog),
        stash_on_path(old.slots[c].q),
    ensures
        unit_did(old, new, c),
{
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    assert(trs_lawful(q2.h3s.conn) && (q2.h3s.conn.v_phase_spec() is Open ==> hs_validated(q2.h3s.conn))) by {
        reveal(pump_step);
    }
    quictls::qsg::feds::lemma_feds_pump(q, now, rnd, q2, ev, prog);
    lemma_grew_fed(q.h3s.conn, q2.h3s.conn, stash_path(q), 0);
}

/// The slot's sends.
#[verifier::spinoff_prover]
proof fn lemma_did_transmit(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        unit_did(old, new, c),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_grew_chain(old, c, now, new, chain, paths, chain.len() - 1);
}

/// A unit: what it does to a slot's connection, and, if it logged a packet, that the connection's invariant is kept.
#[verifier::spinoff_prover]
proof fn lemma_unit_grew(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        stash_on_path(old.slots[c].q),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        unit_did(old, new, c),
{
    hide(unit_did);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            match shell_route(old, d, from) {
                SpecRoute::Existing(e) if old.slots.contains_key(e) && delivered(old, e, d, from, now, rnd, new) => {
                    if c == e {
                        lemma_did_datagram(old, d, from, now, rnd, new, c);
                    } else {
                        assert(new.slots[c] == old.slots[c]);
                        crate::amps::lemma_same_still(old, new, c);
                        lemma_did_still(old, new, c);
                    }
                },
                _ => {
                    lemma_unit_still(old, u, new, c);
                    lemma_did_still(old, new, c);
                },
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if c == slot {
                lemma_did_transmit(old, c, now, new);
            } else {
                assert(new.slots[c] == old.slots[c]);
                crate::amps::lemma_same_still(old, new, c);
                lemma_did_still(old, new, c);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<quic::h3s_event::AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e)) && new.hist == old.hist;
            if c == e {
                lemma_did_pump(old, now, rnd, new, c, ev, prog);
            } else {
                assert(new.slots[c] == old.slots[c]);
                crate::amps::lemma_same_still(old, new, c);
                lemma_did_still(old, new, c);
            }
        },
        _ => {
            lemma_unit_still(old, u, new, c);
            lemma_did_still(old, new, c);
        },
    }
}

/// The datagram a slot keeps is on a path it holds.
proof fn lemma_slot_stash(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        stash_on_path(run[k].slots[c].q),
{
    lemma_slots_on_paths(h, cfg, run, units, k);
    reveal(slots_on_paths);
}

/// A step on no path logged nothing.
proof fn lemma_fed_silent(a: SpecConn, b: SpecConn)
    requires
        conn_fed(a, b, None, 0),
    ensures
        b.rx_log == a.rx_log,
{
    reveal(conn_fed);
    if b.rx_log.len() > a.rx_log.len() {
        assert(None == Some(b.rx_log[a.rx_log.len() as int].path));
    }
    assert(b.rx_log.take(a.rx_log.len() as int) =~= b.rx_log);
}

/// A challenge among the frames sent to `to` is counted.
proof fn lemma_hit_at(fs: Seq<Fr>, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        hits(fs, fs[i].f, fs[i].peer) > 0,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_hit_at(fs.drop_last(), i);
    }
}

proof fn lemma_no_asks(t: Seq<AmpEv>, y: Seq<u8>)
    requires
        forall|i: int| 0 <= i < t.len() ==> !((#[trigger] t[i]) is Asked),
    ensures
        quic::api_spec::chals_by::asked_n(t, y) == 0,
    decreases t.len(),
{
    if t.len() > 0 {
        assert forall|i: int| 0 <= i < t.drop_last().len() implies !((#[trigger] t.drop_last()[i]) is Asked) by {
            assert(t.drop_last()[i] == t[i]);
        }
        lemma_no_asks(t.drop_last(), y);
        assert(!(t[t.len() - 1] is Asked));
    }
}

/// An address answered was sent a challenge.
proof fn lemma_answered_sent(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> (u: int)
    requires
        answered_in(h, a, to, false),
    ensures
        0 <= u < frames_out(h, a).len(),
        frames_out(h, a)[u].peer == to,
        frames_out(h, a)[u].f is PathChallenge,
{
    reveal(answered_in);
    let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h,
        a.take(i), to, d, false);
    let b = a.take(i);
    let s = asks_sent_to(h, b, to);
    let k = choose|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && (#[trigger] s[k]).0 == d && (false ==> s[k].1);
    crate::road_upto::lemma_asks_frames(h, b, to, k);
    assert(b.is_prefix_of(a));
    crate::amps::lemma_more_acts(h, b, a, to);
    assert(crate::amps::asked_to(h, a, s[k].0, to));
    choose|u: int| 0 <= u < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[u]).peer == to && frames_out(h, a)[u].f == SpecFrame::PathChallenge(s[k].0)
}

/// The view after the datagram that made the connection: every address the acts validate is validated.
#[verifier::spinoff_prover]
proof fn lemma_born_at(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId, to: Addr)
    requires
        unit_ok(old, u, new),
        world_ok(new, w),
        amps_told(h, new, w),
        heard_ok(new, w),
        wholes(w.ls, fs),
        !old.slots.contains_key(c),
        new.slots.contains_key(c),
        open_slot(new, c),
        w.who.contains_key(c),
        validated(h, fs[w.who[c]], to),
    ensures
        path_told(new, c, to),
{
    let j = w.who[c];
    let (q, m) = (new.slots[c].q, new.slots[c].addrs);
    let b = q.h3s.conn;
    crate::birthplace::lemma_addrs_new(old, u, new, c);
    let r = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let c0 = quictls::qsg::feds::lemma_feds_accept(r.0, 0, r.1, r.2, r.3, q, r.4);
    assert(hs_validated(b)) by {
        reveal(accepted_ok);
        reveal(open_slot);
    }
    let la = w.ls[j].acts;
    assert(0 <= j < w.ls.len() && strip(fs[j]) == strip(la)) by {
        reveal(wholes);
    }
    lemma_blind_valid(h, fs[j], la, to);
    assert(slot_amp(h, new, w, c)) by {
        reveal(amps_told);
    }
    assert(no_drop(la) && asks_told(h, la, b, m) && crate::opened_from::heard_from(h, la, b, m)) by {
        reveal(amp_told);
    }
    lemma_since_all(h, la, to);
    crate::roads::lemma_plains_told(h, cfg, new, w, fs, c);
    crate::roads::lemma_plains_strip(fs[j]);
    crate::roads::lemma_plains_strip(la);
    assert(takes_fed(c0, b) && (forall|y: int| 0 <= y < b.rx_log.len() ==> (#[trigger] b.rx_log[y]).path == 0)) by {
        reveal(open_slot);
        reveal(conn_fed);
        assert forall|y: int| 0 <= y < b.rx_log.len() implies (#[trigger] b.rx_log[y]).path == 0 by {
            assert(Some(0nat as PathId) == Some(b.rx_log[y].path));
        }
    }
    if exists|x: int| 0 <= x < la.len() && ((#[trigger] la[x]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to) {
        let x = choose|x: int| 0 <= x < la.len() && ((#[trigger] la[x]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        assert(crate::opened_from::addr_held(m, to)) by {
            reveal(crate::opened_from::heard_from);
            assert(la[x] is Opened);
        }
        let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to;
        assert(p == 0);
        assert(la.take(0) =~= Seq::<Act>::empty());
        let y = crate::roads::lemma_plain_new(Seq::<Act>::empty(), la, x);
        assert(rx_pkts(b)[y] == b.rx_log[y].p);
        let e = b.rx_log[y];
        assert(c0.rx_log.len() == 0 && c0.hs.hs_path == 0);
        assert(e.path == 0);
        assert(b.hs.hs_path == c0.hs.hs_path) by {
            reveal(takes_fed);
        }
        assert(validated_in(tr(b.paths.paths, b.hs.hs_path))) by {
            reveal(hs_validated);
            assert(b.rx_log[y].p.kind is Handshake);
        }
        assert(m.contains_key(p) && validated_in(tr(b.paths.paths, p)));
    } else {
        assert(answered_in(h, la, to, false));
        let d = crate::counted::lemma_answered_asked(h, la, to, false);
        let x = choose|x: int| 0 <= x < frames_out(h, la).len() && (#[trigger] frames_out(h, la)[x]).peer == to && frames_out(h, la)[x].f == SpecFrame::PathChallenge(d);
        lemma_hit_at(frames_out(h, la), x);
        reveal(asks_told);
        if m.contains_key(0) && m[0] == to {
            let t = tr(b.paths.paths, 0);
            assert forall|z: int| 0 <= z < t.len() implies !((#[trigger] t[z]) is Asked) by {
                assert(tr(c0.paths.paths, 0).len() == 0);
                reveal(conn_fed);
                assert(!quic::api_spec::conn_on::of_send(t[z]));
            }
            lemma_no_asks(t, d);
            assert(hits(frames_out(h, la), SpecFrame::PathChallenge(d), m[0]) <= quic::api_spec::chals_by::asked_n(tr(b.paths.paths, 0), d));
        } else {
            assert(forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p] != to);
            assert(hits(frames_out(h, la), SpecFrame::PathChallenge(d), to) == 0);
        }
        assert(false);
    }
}

/// ... at view `i + 1`.
#[verifier::spinoff_prover]
proof fn lemma_born_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        validated(h, whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], to),
    ensures
        path_told(run[i + 1], c, to),
{
    hide(server_ok_run);
    lemma_amps_upto(h, cfg, run, units, i + 1);
    crate::wrote::lemma_led_heard(h, cfg, run, units, i + 1);
    lemma_wholes_upto(h, cfg, run, units, i + 1, i + 1);
    lemma_unit_at(h, cfg, run, units, i);
    let w = led_of(run, units, i + 1).0;
    assert(unit_ok(run[i], units[i], run[i + 1]) && world_ok(run[i + 1], w)) by {
        reveal(unit_at);
    }
    lemma_born_at(h, cfg, run[i], units[i], run[i + 1], w, whole_of(run, units, i + 1), c, to);
}

/// A path validated before stays so, at the same address.
proof fn lemma_told_stays(old: SpecServer, new: SpecServer, c: ConnId, to: Addr)
    requires
        forall|p: PathId| tr_grew(tr(old.slots[c].q.h3s.conn.paths.paths, p), #[trigger] tr(new.slots[c].q.h3s.conn.paths.paths, p)),
        crate::recs::addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
        path_told(old, c, to),
    ensures
        path_told(new, c, to),
{
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let (m, m2) = (old.slots[c].addrs, new.slots[c].addrs);
    let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && validated_in(tr(a.paths.paths, p));
    assert(tr_grew(tr(a.paths.paths, p), tr(b.paths.paths, p)));
    quic::amp::lemma_valid_grew(tr(a.paths.paths, p), tr(b.paths.paths, p));
    assert(m2.contains_key(p) && m2[p] == to && validated_in(tr(b.paths.paths, p)));
}

/// A Handshake packet that the unit opened from `to` validated the path for it (RFC 9000 §8.1).
#[verifier::spinoff_prover]
proof fn lemma_told_hs(h: Seq<Ev>, new: SpecServer, a: SpecConn, c: ConnId, x: Seq<Act>, y: Seq<Act>, path: PathId, z: int, to: Addr)
    requires
        opened_on(h, x, y, a, new.slots[c].q.h3s.conn, new.slots[c].addrs, path),
        x.len() <= z < y.len(),
        y[z] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to,
        new.slots[c].q.h3s.conn.rx_log != a.rx_log ==> takes_fed(a, new.slots[c].q.h3s.conn) && hs_validated(new.slots[c].q.h3s.conn),
    ensures
        path_told(new, c, to),
{
    let b = new.slots[c].q.h3s.conn;
    let m2 = new.slots[c].addrs;
    assert(y[z] is Opened);
    let k = choose|k: int| a.rx_log.len() <= k < b.rx_log.len() && (#[trigger] b.rx_log[k]).p == y[z]->Opened_p && b.rx_log[k].path == path;
    assert(b.rx_log != a.rx_log);
    assert(path == b.hs.hs_path) by {
        reveal(takes_fed);
        assert(b.rx_log[k].p.kind is Handshake);
    }
    assert(validated_in(tr(b.paths.paths, path))) by {
        reveal(hs_validated);
        assert(b.rx_log[k].p.kind is Handshake);
    }
    assert(m2.contains_key(path) && m2[path] == to);
}

/// A PATH_RESPONSE that the path for `to` held the challenge of validated it (RFC 9000 §8.2.3).
#[verifier::spinoff_prover]
proof fn lemma_told_answer(old: SpecServer, new: SpecServer, c: ConnId, to: Addr)
    requires
        holds_answer(old, new, c, to),
        new.slots[c].q.h3s.conn.rx_log != old.slots[c].q.h3s.conn.rx_log ==> takes_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn) && trs_lawful(
            new.slots[c].q.h3s.conn),
    ensures
        path_told(new, c, to),
{
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let m2 = new.slots[c].addrs;
    let p = choose|p: PathId| #[trigger] m2.contains_key(p) && m2[p] == to && (validated_in(tr(b.paths.paths, p)) || exists|d: [u8; 8]|
        b.paths.paths.has(p) && #[trigger] quic::path::takes(b.paths.paths.path(p), d) && got_resp(a, b, d) && quic::path::sole_taker(a.paths.paths, p, d));
    if !validated_in(tr(b.paths.paths, p)) {
        let d = choose|d: [u8; 8]| b.paths.paths.has(p) && #[trigger] quic::path::takes(b.paths.paths.path(p), d) && got_resp(a, b, d)
            && quic::path::sole_taker(a.paths.paths, p, d);
        assert(b.rx_log.len() > a.rx_log.len());
        assert(b.paths.paths.state_spec(p) is Validated) by {
            reveal(takes_fed);
        }
        assert(b.paths.paths.wf()) by {
            reveal(trs_lawful);
        }
        b.paths.paths.lemma_wf();
        assert(b.paths.paths.ever(p));
        assert(quic::path::path_ok(b.paths.paths.path(p)));
    }
    assert(m2.contains_key(p) && validated_in(tr(b.paths.paths, p)));
}

/// The first act past `x` that validated `to`, if a Handshake packet, is one of the acts after `x`.
proof fn lemma_hs_new(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, to: Addr) -> (z: int)
    requires
        x.len() <= y.len(),
        y.take(x.len() as int) == x,
        !validated(h, x, to),
        hs_from(h, y, to),
    ensures
        x.len() <= z < y.len(),
        y[z] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to,
{
    let z = choose|z: int| 0 <= z < y.len() && is_hs_from(h, #[trigger] y[z], to);
    if z < x.len() {
        assert(y.take(x.len() as int)[z] == x[z]);
        assert(x[z] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
    }
    z
}

/// What a unit did, of a connection still open (apart: the open term sends Z3 into a matching loop among other facts).
proof fn lemma_open_did(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        unit_did(old, new, c),
        open_slot(new, c),
    ensures
        ({
            let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            &&& forall|p: PathId| tr_grew(tr(a.paths.paths, p), #[trigger] tr(b.paths.paths, p))
            &&& b.rx_log != a.rx_log ==> takes_fed(a, b) && hs_validated(b) && trs_lawful(b)
        }),
{
    reveal(open_slot);
}

proof fn lemma_amp_rs(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        slot_amp(h, s, w, c),
    ensures
        s.slots[c].q.h3s.conn.rs is Some,
{
    reveal(amp_told);
}

/// A slot's connection has its recovery.
proof fn lemma_slot_rs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        run[k].slots[c].q.h3s.conn.rs is Some,
{
    hide(server_ok_run);
    hide(led_of);
    lemma_amps_upto(h, cfg, run, units, k);
    let w = led_of(run, units, k).0;
    assert(slot_amp(h, run[k], w, c)) by {
        reveal(amps_told);
    }
    lemma_amp_rs(h, run[k], w, c);
}

/// A connection open after a unit was open before it (nothing reopens).
proof fn lemma_open_before(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        grew(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
        open_slot(new, c),
    ensures
        open_slot(old, c),
{
    reveal(open_slot);
}

/// Each unit of a run was run at the server's clock.
proof fn lemma_turn_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_turn(run[i], units[i]),
{
}

/// What one unit keeps and takes of an open slot's paths.
#[verifier::opaque]
spec fn told_facts(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    &&& forall|p: PathId| tr_grew(tr(a.paths.paths, p), #[trigger] tr(b.paths.paths, p))
    &&& crate::recs::addrs_grew(old.slots[c].addrs, new.slots[c].addrs)
    &&& b.rx_log != a.rx_log ==> takes_fed(a, b) && hs_validated(b) && trs_lawful(b)
}

#[verifier::spinoff_prover]
proof fn lemma_told_facts(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        open_slot(new, c),
        old.slots[c].q.h3s.conn.rs is Some,
        stash_on_path(old.slots[c].q),
    ensures
        told_facts(old, new, c),
{
    hide(unit_ok);
    hide(unit_turn);
    hide(unit_did);
    lemma_unit_grew(old, u, new, c);
    lemma_open_did(old, new, c);
    crate::birthplace::lemma_addrs_on(old, u, new, c);
    reveal(told_facts);
}

/// The three ways the acts `y` came to validate `to`: before the unit, by a Handshake packet of it, or by a PATH_RESPONSE.
#[verifier::spinoff_prover]
proof fn lemma_told_cases(h: Seq<Ev>, old: SpecServer, new: SpecServer, c: ConnId, x: Seq<Act>, y: Seq<Act>, path: PathId, to: Addr)
    requires
        told_facts(old, new, c),
        x.len() <= y.len(),
        y.take(x.len() as int) == x,
        opened_on(h, x, y, old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, new.slots[c].addrs, path),
        validated(h, x, to) ==> path_told(old, c, to),
        !validated(h, x, to) && validated(h, y, to) && !hs_from(h, y, to) ==> holds_answer(old, new, c, to),
        validated(h, y, to),
    ensures
        path_told(new, c, to),
{
    hide(path_told);
    hide(holds_answer);
    hide(opened_on);
    hide(validated);
    hide(hs_from);
    reveal(told_facts);
    if validated(h, x, to) {
        lemma_told_stays(old, new, c, to);
    } else if hs_from(h, y, to) {
        let z = lemma_hs_new(h, x, y, to);
        lemma_told_hs(h, new, old.slots[c].q.h3s.conn, c, x, y, path, z, to);
    } else {
        lemma_told_answer(old, new, c, to);
    }
}

/// One unit of a slot that was there, by the acts `x` before it and `y` after it.
#[verifier::spinoff_prover]
proof fn lemma_told_at(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Seq<Act>, y: Seq<Act>, path: PathId, to: Addr)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        open_slot(new, c),
        old.slots[c].q.h3s.conn.rs is Some,
        stash_on_path(old.slots[c].q),
        x.len() <= y.len(),
        y.take(x.len() as int) == x,
        opened_on(h, x, y, old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, new.slots[c].addrs, path),
        validated(h, x, to) ==> path_told(old, c, to),
        !validated(h, x, to) && validated(h, y, to) && !hs_from(h, y, to) ==> holds_answer(old, new, c, to),
        validated(h, y, to),
    ensures
        path_told(new, c, to),
{
    hide(unit_ok);
    hide(unit_turn);
    hide(path_told);
    hide(holds_answer);
    hide(opened_on);
    hide(validated);
    hide(hs_from);
    lemma_told_facts(old, u, new, c);
    lemma_told_cases(h, old, new, c, x, y, path, to);
}

/// The first act past `x` that validated `to`, by a PATH_RESPONSE: the act, its data, and that the data counted for `to` as `x`
/// ends, the acts between having sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_answer_new(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, p: SpecConn, to: Addr) -> (r: (int, Seq<u8>))
    requires
        x.len() <= y.len(),
        y.take(x.len() as int) == x,
        no_drop(y),
        !validated(h, x, to),
        validated(h, y, to),
        !hs_from(h, y, to),
        crate::roads::heard_alone(x, y, p),
    ensures
        x.len() <= r.0 < y.len(),
        y[r.0] is Opened,
        answered_by(y[r.0], r.1),
        answer_counts(h, x, to, r.1, false),
        p.paths.paths.wf(),
{
    crate::amps::lemma_since_all(h, y, to);
    assert(answered_in(h, y, to, false));
    reveal(answered_in);
    let (z, d) = choose|z: int, d: Seq<u8>| #![trigger answered_by(y[z], d)] 0 <= z < y.len() && answered_by(y[z], d) && answer_counts(h, y.take(z), to, d, false);
    assert(no_drop(x)) by {
        assert forall|i: int| 0 <= i < x.len() implies !((#[trigger] x[i]) is Dropped) by {
            assert(x[i] == y[i]) by {
                assert(y.take(x.len() as int)[i] == y[i]);
            }
        }
    }
    if z < x.len() {
        assert(y.take(x.len() as int)[z] == y[z]);
        assert(x.take(z) =~= y.take(z)) by {
            assert forall|i: int| 0 <= i < z implies x.take(z)[i] == y.take(z)[i] by {
                assert(y.take(x.len() as int)[i] == y[i]);
            }
        }
        assert(answered_by(x[z], d) && answer_counts(h, x.take(z), to, d, false));
        assert(answered_in(h, x, to, false));
        crate::amps::lemma_since_all(h, x, to);
        assert(validated(h, x, to));
    }
    assert(y[z] is Opened);
    reveal(crate::roads::heard_alone);
    let w = y.take(z);
    assert(no_drop(w)) by {
        assert forall|i: int| 0 <= i < w.len() implies !((#[trigger] w[i]) is Dropped) by {
            assert(w[i] == y[i]);
        }
    }
    assert forall|t: Addr| #[trigger] asks_sent_to(h, w, t) == asks_sent_to(h, x, t) by {
        lemma_asks_unsent(h, x, y, z, t);
    }
    reveal(counted_elsewhere);
    assert(counted_at(h, x, to, d, false)) by {
        assert(asks_sent_to(h, w, to) == asks_sent_to(h, x, to));
    }
    assert(!counted_elsewhere(h, x, to, d)) by {
        if counted_elsewhere(h, x, to, d) {
            let t = choose|t: Addr| t != to && #[trigger] counted_at(h, since_drop(h, x, t), t, d, false);
            crate::amps::lemma_since_all(h, x, t);
            crate::amps::lemma_since_all(h, w, t);
            assert(asks_sent_to(h, w, t) == asks_sent_to(h, x, t));
            assert(counted_at(h, since_drop(h, w, t), t, d, false));
            assert(counted_elsewhere(h, w, to, d));
        }
    }
    (z, d)
}

/// Acts that send no datagram add no challenge sent.
proof fn lemma_asks_unsent(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, z: int, to: Addr)
    requires
        x.len() <= z <= y.len(),
        y.take(x.len() as int) == x,
        forall|i: int| x.len() <= i < y.len() ==> !((#[trigger] y[i]) is Sent),
    ensures
        asks_sent_to(h, y.take(z), to) == asks_sent_to(h, x, to),
    decreases z,
{
    if z == x.len() {
        assert(y.take(z) == x);
    } else {
        lemma_asks_unsent(h, x, y, z - 1, to);
        assert(y.take(z) =~= y.take(z - 1).push(y[z - 1]));
        crate::counted::lemma_asks_unsent_push(h, y.take(z - 1), y[z - 1], to);
    }
}

/// What the table before a unit says of an answer that counts for `to` then: a path for `to` sent the data among its newest, and
/// no other path did (`counted::claims_told`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_answer_table(h: Seq<Ev>, a: Seq<Act>, pa: Paths, m: Map<PathId, Addr>, to: Addr, d: [u8; 8]) -> (p: PathId)
    requires
        crate::counted::takes_counted(h, a, pa, m),
        no_drop(a),
        addrs_apart(m),
        forall|x: PathId| #[trigger] pa.has(x) <==> m.contains_key(x),
        answer_counts(h, a, to, d@, false),
    ensures
        m.contains_key(p),
        m[p] == to,
        pa.has(p),
        quic::path::recent(pa.path(p), d),
        !quic::path::sent_elsewhere(pa, p, d),
{
    assert(crate::counted::claims_told(h, a, pa, m)) by {
        reveal(crate::counted::takes_counted);
    }
    assert(counted_at(h, a, to, d@, false));
    let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && pa.has(p) && quic::path::recent(pa.path(p), d);
    if quic::path::sent_elsewhere(pa, p, d) {
        let r = choose|r: PathId| r != p && #[trigger] pa.has(r) && quic::path::recent(pa.path(r), d);
        assert(m.contains_key(r));
        assert(counted_at(h, a, m[r], d@, false));
        assert(m[r] != to);
        crate::amps::lemma_since_all(h, a, m[r]);
        assert(counted_at(h, since_drop(h, a, m[r]), m[r], d@, false));
        reveal(counted_elsewhere);
        assert(counted_elsewhere(h, a, to, d@));
    }
    p
}

/// A packet of the log that has the data `d` in a PATH_RESPONSE.
pub(crate) proof fn lemma_logged_resp(a: SpecConn, b: SpecConn, o: Act, path: PathId, d: Seq<u8>)
    requires
        o is Opened,
        answered_by(o, d),
        exists|x: int| a.rx_log.len() <= x < b.rx_log.len() && (#[trigger] b.rx_log[x]).p == o->Opened_p && b.rx_log[x].path == path,
    ensures
        forall|e: [u8; 8]| #[trigger] e@ == d ==> got_resp(a, b, e),
        b.rx_log != a.rx_log,
{
    let x = choose|x: int| a.rx_log.len() <= x < b.rx_log.len() && (#[trigger] b.rx_log[x]).p == o->Opened_p && b.rx_log[x].path == path;
    assert(quic::api_spec::conn_fed::answers(b.rx_log[x], d));
}

/// What the unit's connection `b` took, of a path that the table before (`a`) had as the sole taker of the data: its path holds it
/// still, or is validated.
#[verifier::spinoff_prover]
proof fn lemma_table_holds(a: SpecConn, b: SpecConn, p: PathId, d: [u8; 8])
    requires
        takes_fed(a, b),
        trs_lawful(b),
        a.paths.paths.has(p),
        b.paths.paths.has(p),
        quic::path::recent(a.paths.paths.path(p), d),
        !quic::path::sent_elsewhere(a.paths.paths, p, d),
    ensures
        validated_in(tr(b.paths.paths, p)) || quic::path::takes(b.paths.paths.path(p), d) && quic::path::sole_taker(a.paths.paths, p, d),
{
    let (x, y) = (a.paths.paths, b.paths.paths);
    reveal(takes_fed);
    assert(quic::conn::chal_same(quic::conn::known_path(x, p), y.path(p)));
    assert(y.wf()) by {
        reveal(trs_lawful);
    }
    y.lemma_wf();
    assert(quic::path::path_ok(y.path(p)));
    if !validated_in(tr(y, p)) {
        assert(!(y.state_spec(p) is Validated));
        crate::paths_resp::lemma_recent_taken(y, p, d);
    }
}

/// The unit's table holds the answer, of the acts `x` of a life as the unit began and `y` as it ended: an address that `y` first
/// validated by a PATH_RESPONSE, the table before (`counted::takes_counted`) has at that address among the newest sent and at no
/// other; a path never validated takes each of those (`chals_by::lemma_newest_taken`); and no challenge was sent in the unit
/// (`roads::heard_alone`).
#[verifier::spinoff_prover]
proof fn lemma_held_answer(h: Seq<Ev>, old: SpecServer, new: SpecServer, c: ConnId, to: Addr, x: Seq<Act>, path: PathId, o: Act, d: Seq<u8>)
    requires
        no_drop(x),
        answer_counts(h, x, to, d, false),
        o is Opened,
        answered_by(o, d),
        exists|v: int| old.slots[c].q.h3s.conn.rx_log.len() <= v < new.slots[c].q.h3s.conn.rx_log.len() && (#[trigger] new.slots[c].q.h3s.conn.rx_log[v]).p
            == o->Opened_p && new.slots[c].q.h3s.conn.rx_log[v].path == path,
        crate::counted::takes_counted(h, x, old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs),
        forall|a: Addr, y: Seq<u8>| #[trigger] counted_at(h, x, a, y, false) ==> exists|e: [u8; 8]| e@ == y,
        addrs_apart(old.slots[c].addrs),
        forall|p: PathId| #[trigger] old.slots[c].q.h3s.conn.paths.paths.has(p) <==> old.slots[c].addrs.contains_key(p),
        forall|p: PathId| #[trigger] new.slots[c].q.h3s.conn.paths.paths.has(p) <==> new.slots[c].addrs.contains_key(p),
        new.slots[c].q.h3s.conn.rx_log != old.slots[c].q.h3s.conn.rx_log ==> takes_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn) && trs_lawful(
            new.slots[c].q.h3s.conn),
        crate::recs::addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
    ensures
        holds_answer(old, new, c, to),
{
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let (m, m2) = (old.slots[c].addrs, new.slots[c].addrs);
    assert(counted_at(h, x, to, d, false)) by {
        reveal(answer_counts);
    }
    let e = choose|e: [u8; 8]| e@ == d;
    assert(e@ == d);
    lemma_logged_resp(a, b, o, path, d);
    assert(got_resp(a, b, e));
    let p = lemma_answer_table(h, x, a.paths.paths, m, to, e);
    assert(m2.contains_key(p) && m2[p] == to && b.paths.paths.has(p));
    lemma_table_holds(a, b, p, e);
}

/// The packet that act `z` of the unit opened, as the connection logged it.
pub(crate) proof fn lemma_opened_at(h: Seq<Ev>, x: Seq<Act>, y: Seq<Act>, a: SpecConn, b: SpecConn, m: Map<PathId, Addr>, path: PathId, z: int)
    requires
        opened_on(h, x, y, a, b, m, path),
        x.len() <= z < y.len(),
        y[z] is Opened,
    ensures
        exists|v: int| a.rx_log.len() <= v < b.rx_log.len() && (#[trigger] b.rx_log[v]).p == y[z]->Opened_p && b.rx_log[v].path == path,
{
}

/// What unit `i`'s step did to the connection of slot `c`, and its addresses.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_step_fed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let (a, b) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
            b.rx_log != a.rx_log ==> takes_fed(a, b) && trs_lawful(b)
        }),
        crate::recs::addrs_grew(run[i].slots[c].addrs, run[i + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    lemma_slot_stash(h, cfg, run, units, i, c);
    lemma_slot_rs(h, cfg, run, units, i, c);
    lemma_turn_of(h, cfg, run, units, i);
    lemma_told_facts(old, u, new, c);
    let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    assert((b.rx_log != a.rx_log ==> takes_fed(a, b) && trs_lawful(b)) && crate::recs::addrs_grew(old.slots[c].addrs, new.slots[c].addrs)) by {
        reveal(told_facts);
    }
}

/// ... of unit `i` of a run.
#[verifier::spinoff_prover]
proof fn lemma_step_answer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        led_of(run, units, i + 1).0.who.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            let (x, y) = (whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j]);
            !validated(h, x, to) && validated(h, y, to) && !hs_from(h, y, to) ==> holds_answer(run[i], run[i + 1], c, to)
        }),
{
    let j = led_of(run, units, i + 1).0.who[c];
    let (x, y) = (whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j]);
    if !validated(h, x, to) && validated(h, y, to) && !hs_from(h, y, to) {
        let path = crate::roads::lemma_new_from(h, cfg, run, units, i, c);
        let (old, new) = (run[i], run[i + 1]);
        let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
        lemma_step_fed(h, cfg, run, units, i, c);
        crate::paths_agree::lemma_view_no_drop(h, cfg, run, units, i + 1, c);
        let (z, d) = lemma_answer_new(h, x, y, a, to);
        let o = y[z];
        lemma_opened_at(h, x, y, a, b, new.slots[c].addrs, path, z);
        assert(no_drop(x)) by {
            assert forall|v: int| 0 <= v < x.len() implies !((#[trigger] x[v]) is Dropped) by {
                assert(y.take(x.len() as int)[v] == y[v]);
            }
        }
        crate::paths_agree::lemma_view_keys(h, cfg, run, units, i, c);
        crate::paths_agree::lemma_view_keys(h, cfg, run, units, i + 1, c);
        crate::paths_agree::lemma_view_counts(h, cfg, run, units, i, c);
        lemma_held_answer(h, old, new, c, to, x, path, o, d);
    }
}

/// ... at views `i` and `i + 1`.
#[verifier::spinoff_prover]
proof fn lemma_told_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        validated(h, whole_of(run, units, i)[led_of(run, units, i + 1).0.who[c]], to) ==> path_told(run[i], c, to),
        validated(h, whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], to),
    ensures
        path_told(run[i + 1], c, to),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let w = led_of(run, units, i).0;
    let j = led_of(run, units, i + 1).0.who[c];
    let (x, y) = (whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j]);
    let path = crate::roads::lemma_new_from(h, cfg, run, units, i, c);
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_slot_stash(h, cfg, run, units, i, c);
    lemma_slot_rs(h, cfg, run, units, i, c);
    lemma_turn_of(h, cfg, run, units, i);
    lemma_step_answer(h, cfg, run, units, i, c, to);
    assert(!validated(h, x, to) && validated(h, y, to) && !hs_from(h, y, to) ==> holds_answer(old, new, c, to));
    lemma_told_at(h, old, u, new, c, x, y, path, to);
}

/// At each view of an open slot, of every address that the acts of its life validate.
#[verifier::spinoff_prover]
proof fn lemma_told_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        open_slot(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        validated(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], to),
    ensures
        path_told(run[k], c, to),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    } else {
        let i = k - 1;
        if !run[i].slots.contains_key(c) {
            lemma_born_told(h, cfg, run, units, i, c, to);
        } else {
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            lemma_unit_at(h, cfg, run, units, i);
            assert(unit_ok(run[i], units[i], run[i + 1]) && world_ok(run[i], w) && world_ok(run[i + 1], w2)) by {
                reveal(unit_at);
            }
            assert(run[i].slots.dom().contains(c));
            assert(w.who.dom().contains(c));
            assert(w.who.contains_key(c));
            crate::home_rtt::lemma_same_who(h, run[i], units[i], run[i + 1], w, w2, c);
            lemma_slot_stash(h, cfg, run, units, i, c);
            lemma_slot_rs(h, cfg, run, units, i, c);
            lemma_unit_grew(run[i], units[i], run[i + 1], c);
            assert(grew(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn)) by {
                reveal(unit_did);
            }
            lemma_open_before(run[i], run[i + 1], c);
            if validated(h, whole_of(run, units, i)[w2.who[c]], to) {
                lemma_told_upto(h, cfg, run, units, i, c, to);
            }
            lemma_told_step(h, cfg, run, units, i, c, to);
        }
    }
}

/// A path told validated: the acts validate its address (`lemma_paths_valid`).
proof fn lemma_told_valid(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        path_told(run[k], c, to),
    ensures
        validated(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], to),
{
    hide(server_ok_run);
    lemma_paths_valid(h, cfg, run, units, k, c);
    let (a, ps, m) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs);
    let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && validated_in(tr(ps, p));
    assert(m.contains_key(p) && m[p] == to && validated_in(tr(ps, p)));
    assert(validated(h, a, m[p]));
}

/// At view `k` of an open slot, the acts and its path table validate the same addresses: `to` is `master::validated` by the
/// whole acts of the life exactly when the path for `to` is validated (or was).
#[verifier::spinoff_prover]
pub proof fn lemma_paths_same(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        open_slot(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        forall|to: Addr| #[trigger] validated(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], to) <==> path_told(run[k], c, to),
{
    hide(server_ok_run);
    lemma_of_server(h, cfg, run, units);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    assert forall|to: Addr| #[trigger] validated(h, a, to) <==> path_told(run[k], c, to) by {
        if validated(h, a, to) {
            lemma_told_upto(h, cfg, run, units, k, c, to);
        }
        if path_told(run[k], c, to) {
            lemma_told_valid(h, cfg, run, units, k, c, to);
        }
    }
}

} // verus!
