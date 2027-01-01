//! The round-trip step of `road_upto` (row mm-rec-paths; docs/areas/cl-recpaths5.md): the round trips at view `m`, from the road at
//! every view up to `m`, by the walk (`paths_all::lemma_rtt_upto`). The road part of `dg_held` is read off `road_view` at the view
//! before the datagram; what that does not say is `dg_left`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone_paths::{open_one, rtts_at};
use crate::home_unit::hears;
#[cfg(verus_keep_ghost)]
use quictls::one_short::short_at_end;
use crate::lives::*;
use crate::master::*;
use crate::paths_all::*;
use crate::paths_heard::{dg_case, dg_of, lasting_new, new_case};
use crate::paths_run::{lasting_views, open_led, rtt_told, rtt_view};
use crate::paths_unit::{roads_kept, Dg};
use crate::pathed::road;
use crate::road_upto::*;
use crate::calm_road::{calm_before, lemma_calm_road};
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quictls::glue::TlsCall;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::ack_tp_in;
#[cfg(verus_keep_ghost)]
use crate::home_rtt::tps_as;
#[cfg(verus_keep_ghost)]
use crate::paths_carry::carried;

verus! {

/// What `road_view` before a datagram does not say of its packets, of entry `k`: where the path the acts were on as it arrived
/// had failed validation already (elsewhere `calm_road::lemma_calm_road` says it), the acts before the entry have the connection
/// there still.
pub open spec fn entry_left(g: Dg, k: int) -> bool {
    path_failed(g.h, g.cfg, g.l, g.b, current_path(g.h, g.cfg, g.l, g.b)) ==> current_path(g.h, g.cfg, g.l, g.laid(k)) == current_path(g.h, g.cfg, g.l, g.b)
}

/// Open (row mm-rec-paths), of each datagram heard on a path the slot had:
/// - the deadline of a path's validation has passed by the datagram's time, the server's timers not having seen it: the path
///   the acts are on, which failed, stays theirs over the datagram's entries (`entry_left`);
/// - a path the acts already hold failed before the datagram, the server's timers not having seen it (`road_view`'s second case),
///   is the one the acts are on.
/// Of the datagram of unit `i`.
#[verifier::opaque]
pub open spec fn dg_left_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> bool {
    forall|c: ConnId|
        led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && #[trigger] dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) && run[i + 1].slots[c] != run[i].slots[c] ==> {
            let g = dg_of(cfg, ls, run, units, h, i, c);
            &&& forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got ==> entry_left(g, k)
            &&& path_failed(h, cfg, g.l, g.b, road(run[i], c)) ==> road(run[i], c) == current_path(h, cfg, g.l, g.b)
        }
}

/// ... of every datagram of the run.
#[verifier::opaque]
pub open spec fn dg_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < units.len() ==> #[trigger] dg_left_at(h, cfg, ls, run, units, i)
}

/// `dg_held` of the units before `m`, from the road at the views up to `m`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_dg_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        open_carried_upto(h, cfg, ls, run, units, units.len() as int),
        0 <= m <= units.len(),
        forall|i: int| 0 <= i < m ==> #[trigger] dg_left_at(h, cfg, ls, run, units, i),
        road_upto(h, cfg, ls, run, units, m),
    ensures
        dg_held_upto(h, cfg, ls, run, units, m),
    decreases m,
{
    hide(server_ok_run);
    if m > 0 {
        assert(road_upto(h, cfg, ls, run, units, m - 1)) by {
            reveal(road_upto);
        }
        lemma_dg_road(h, cfg, ls, run, units, m - 1);
    }
    reveal(dg_held_upto);
    assert forall|i: int, c: ConnId|
        0 <= i < m && i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) implies roads_kept(#[trigger] dg_of(cfg, ls, run, units, h, i, c))
        && lasting_new(h, cfg, ls, run, units, i, c) by {
        crate::paths_run::lemma_was_open(h, cfg, run, units, i, c);
        assert(open_one(run, units, i, c));
        assert(lasting_new(h, cfg, ls, run, units, i, c)) by {
            assert(open_led(run, units, i, c));
            lemma_upto_less(h, cfg, ls, run, units, i, m - 1);
            lemma_upto_less(h, cfg, ls, run, units, i, units.len() as int);
            crate::paths_lasts::lemma_lasting_at(h, cfg, ls, run, units, i, c);
        }
        assert(road_view(h, cfg, ls, run, units, i, c)) by {
            reveal(road_upto);
        }
        lemma_roads_of(h, cfg, ls, run, units, i, c);
    }
}

/// ... of one datagram.
#[verifier::spinoff_prover]
proof fn lemma_roads_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        dg_case(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        road_view(h, cfg, ls, run, units, i, c),
        dg_left_at(h, cfg, ls, run, units, i),
    ensures
        roads_kept(dg_of(cfg, ls, run, units, h, i, c)),
{
    hide(server_ok_run);
    let g = dg_of(cfg, ls, run, units, h, i, c);
    crate::paths_rtt::lemma_apart_at(h, cfg, run, units, i, c);
    reveal(dg_left_at);
    reveal(roads_kept);
    if units[i] is Datagram {
        assert(hears(run[i], units[i], run[i + 1], c) && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open);
        crate::paths_heard::lemma_dg_short(h, cfg, run, units, i, c);
        assert(g.log == run[i + 1].slots[c].q.log && g.n0 == run[i].slots[c].q.log.len());
    } else {
        assert(units[i] is Pump && hears(run[i], units[i], run[i + 1], c));
        crate::paths_run::lemma_was_open(h, cfg, run, units, i, c);
        assert(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open);
        crate::paths_heard::lemma_pg_short(h, cfg, run, units, i, c);
        assert(g == crate::paths_pumped::pg_of(cfg, ls, run, units, h, i, c));
        assert(g.log == run[i + 1].slots[c].q.log && g.n0 == run[i].slots[c].q.log.len());
    }
    // a unit that left the slot as it was entered nothing
    if run[i + 1].slots[c] == run[i].slots[c] {
        return;
    }
    assert forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got implies current_path(g.h, g.cfg, g.l, g.laid(k))
        == current_path(g.h, g.cfg, g.l, g.b) by {
        assert(entry_left(g, k));
        if calm_before(g) {
            assert forall|j: int| g.n0 <= j < k && (#[trigger] g.log[j]) is Got implies !(g.log[j]->Got_p.kind is OneRtt) by {
                reveal(short_at_end);
            }
            lemma_calm_road(g, k);
        }
    }
    let q = run[i].slots[c].q.h3s.conn.paths.paths.active_spec();
    assert(g.b == whole_of(run, units, i)[led_of(run, units, i).0.who[c]] && g.l == ls[led_of(run, units, i).0.who[c]] && g.h == h && g.cfg == cfg);
    assert(run[i].slots[c].addrs.contains_key(q));
    // on a path that the slot did not have, the others keep their addresses
    assert(g.m.contains_key(q) && g.m[q] == run[i].slots[c].addrs[q]) by {
        if new_case(run, units, i, c) {
            reveal(crate::home_unit::hears);
        }
    }
    assert(g.w == q) by {
        if units[i] is Pump {
            assert(g == crate::paths_pumped::pg_of(cfg, ls, run, units, h, i, c));
        }
        assert(g.w == quic::api_spec::evict::path_slot(q));
        assert(q < quic::path::MAX_PATHS);
    }
    assert(g.m[g.w] == current_path(h, cfg, g.l, g.b));
}

/// The round-trip step at one view, from the datagrams before it.
#[verifier::spinoff_prover]
pub proof fn lemma_rtts_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        open_carried_upto(h, cfg, ls, run, units, units.len() as int),
        0 <= m <= units.len(),
        forall|i: int| 0 <= i < m ==> #[trigger] dg_left_at(h, cfg, ls, run, units, i),
        road_upto(h, cfg, ls, run, units, m),
        rtts_upto(h, cfg, ls, run, units, m - 1),
    ensures
        rtts_upto(h, cfg, ls, run, units, m),
{
    hide(server_ok_run);
    crate::resting::lemma_tps_back(h, cfg, run, units, ls, m, units.len() as int);
    lemma_upto_less(h, cfg, ls, run, units, m, units.len() as int);
    lemma_dg_road(h, cfg, ls, run, units, m);
    lemma_rtt_upto(h, cfg, ls, run, units, m);
    reveal(rtts_upto);
    assert forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_one(run, units, k, c) implies rtts_at(h, cfg, ls, run, units, k, c) by {
        assert(open_led(run, units, k, c));
        reveal(rtts_at);
        reveal(rtt_view);
        reveal(rtt_told);
    }
}

/// The round-trip step (RFC 9002 §5).
#[verifier::spinoff_prover]
pub proof fn lemma_rtts_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        open_carried_upto(h, cfg, ls, run, units, units.len() as int),
        dg_left(h, cfg, ls, run, units),
    ensures
        rtts_step(h, cfg, ls, run, units),
{
    hide(server_ok_run);
    reveal(rtts_step);
    assert forall|m: int| 0 <= m <= units.len() && #[trigger] road_upto(h, cfg, ls, run, units, m) && rtts_upto(h, cfg, ls, run, units, m - 1)
        implies rtts_upto(h, cfg, ls, run, units, m) by {
        assert forall|i: int| 0 <= i < m implies #[trigger] dg_left_at(h, cfg, ls, run, units, i) by {
            reveal(dg_left);
        }
        lemma_rtts_next(h, cfg, ls, run, units, m);
    }
}

} // verus!
