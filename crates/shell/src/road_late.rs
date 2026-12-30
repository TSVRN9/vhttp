//! The road step of a datagram of a connection whose path the acts already hold failed (`road_upto::road_view`, row mm-rec-paths). The
//! server has served the connection's due timers before the datagram (`wake::worked_run`); that it then is on no failed path is not yet
//! proved (row mm-late-answer), so the step is proved but for `left_behind`.
use vstd::prelude::*;

use crate::exact::*;
use crate::gone_paths::open_one;
use crate::home_unit::hears;
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::road_dgram::{
    heard_acts, lemma_pathed_road, lemma_unit_pathed, lemma_view_made, lemma_went_none, lemma_went_stops, moved_by_packet, takes,
    unit_done, unit_made,
};
use crate::road_units::{calms, lemma_calm_road};
use crate::road_upto::road_view;
use crate::theorem::*;
use crate::woven::whole_of;
use quic::route::ConnId;

verus! {

/// The server stayed on `from`, and the acts `g` after the datagram are neither there nor hold that path failed: a late answer took the
/// failure back after they had gone from it (carryover mm-rec-paths: RFC 9000 §8.2.4 lets the server take an answer until it abandons).
#[verifier::opaque]
pub open spec fn left_behind(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, from: Addr, to: Addr) -> bool {
    &&& to == from
    &&& !path_failed(h, cfg, l, g, from)
    &&& current_path(h, cfg, l, g) != from
}

/// Where a datagram moved the server's path, the acts after it are on the new one, or hold it failed: whatever they were on before.
#[verifier::spinoff_prover]
proof fn lemma_moved_road(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, from: Addr, to: Addr)
    requires
        b.len() > 0,
        heard_acts(b, a),
        to != from,
        last_opened(a, b.len() as int) == 0 ==> to == from,
    ensures
        ({
            let g = pathed(h, a, b.len() as int, from, to);
            to == current_path(h, cfg, l, g) || path_failed(h, cfg, l, g, to)
        }),
{
    let n = b.len() as int;
    let m = last_opened(a, n);
    assert(a.take(n) =~= b);
    lemma_last_opened(a, n);
    reveal(pathed);
    // the acts before the last packet: no 1-RTT packet among them
    let p = a.take(m - 1);
    assert(a[m - 1] is Opened);
    assert forall|i: int| 0 <= n <= i < p.len() && (#[trigger] p[i]) is Opened implies !(p[i]->Opened_p.kind is OneRtt) by {
        assert(p[i] == a[i]);
    }
    let t = a.take(m);
    assert(t.drop_last() =~= p);
    assert(t.last() == a[m - 1]);
    lemma_went_stops(h, a, n, from, m);
    if went(h, a, n, from) != to {
        let g = turned(a, m, to);
        let s = t.push(Act::Path { to });
        assert(g.take(m + 1) =~= s);
        assert(s.last() == (Act::Path { to }));
        assert(current_path(h, cfg, l, s) == to);
        assert(calms(h, frames_in(h, s), s, g, to)) by {
            assert forall|i: int| s.len() <= i < g.len() implies crate::road_units::calm(h, frames_in(h, s), #[trigger] g[i], to) by {
                assert(g[i] == a[i - 1]);
                assert(!(a[i - 1] is Opened));
            }
        }
        lemma_calm_road(h, cfg, l, s, g, to);
    } else {
        assert(follows(t)) by {
            if !follows(t) {
                lemma_went_none(h, p, n, from);
            }
        }
        assert(to == current_path(h, cfg, l, t));
        assert(calms(h, frames_in(h, t), t, a, to)) by {
            assert forall|i: int| t.len() <= i < a.len() implies crate::road_units::calm(h, frames_in(h, t), #[trigger] a[i], to) by {
                assert(!(a[i] is Opened));
            }
        }
        lemma_calm_road(h, cfg, l, t, a, to);
    }
}

/// So of the unit's acts, where the server's path moved.
#[verifier::spinoff_prover]
proof fn lemma_done_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        unit_done(h, run, units, k, c),
        whole_of(run, units, k)[led_of(run, units, k).0.who[c]].len() > 0,
        road(run[k + 1], c) != road(run[k], c),
    ensures
        ({
            let g = whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]];
            road(run[k + 1], c) == current_path(h, cfg, l, g) || path_failed(h, cfg, l, g, road(run[k + 1], c))
        }),
{
    hide(led_of);
    hide(whole_of);
    hide(current_path);
    hide(path_failed);
    reveal(unit_done);
    let j = led_of(run, units, k).0.who[c];
    let (b, g) = (whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j]);
    let (from, to) = (road(run[k], c), road(run[k + 1], c));
    let hn = run[k + 1].hist;
    let a = choose|a: Seq<Act>| #[trigger] unit_made(hn, h, b, a, from, to, g);
    reveal(unit_made);
    assert(b.len() <= a.len()) by {
        assert(heard_acts(b, a));
    }
    assert(exists|i: int| b.len() <= i < g.len() && (#[trigger] g[i]) is Opened) by {
        reveal(moved_by_packet);
    }
    lemma_pathed_road(hn, h, a, b.len() as int, from, to, g);
    lemma_moved_road(h, cfg, l, b, a, from, to);
}

/// The road step of such a datagram, but where the path is left behind.
#[verifier::spinoff_prover]
pub proof fn lemma_road_late(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        takes(run[k], units[k], c),
        hears(run[k], units[k], run[k + 1], c),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        whole_of(run, units, k)[led_of(run, units, k).0.who[c]].len() > 0,
        run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
        !left_behind(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]],
            road(run[k], c),
            road(run[k + 1], c),
        ),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    hide(current_path);
    hide(path_failed);
    hide(road_view);
    let j = led_of(run, units, k).0.who[c];
    let (b, g) = (whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j]);
    let (from, to) = (road(run[k], c), road(run[k + 1], c));
    lemma_unit_pathed(h, cfg, run, units, k, c);
    if to != from {
        lemma_done_moved(h, cfg, ls[j], run, units, k, c);
    }
    assert(to == current_path(h, cfg, ls[j], g) || path_failed(h, cfg, ls[j], g, to)) by {
        reveal(left_behind);
    }
    lemma_view_made(h, cfg, ls, run, units, k + 1, c, j, g);
}

} // verus!
