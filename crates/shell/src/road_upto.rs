//! The road and the views' round trips, together (row mm-path-act item 4; docs/areas/cl-recpaths5.md). Neither is proved alone: the
//! server drops a path that failed validation at a deadline its own estimates gave, and its estimates are the acts' only if every
//! earlier packet went where the acts say. So two steps, each given the other up to where it needs it, and one induction
//! (`lemma_road_rtts`):
//! - the road step (`road_step`): the road at view `m + 1`, given road and round trips at every view up to `m`;
//! - the round-trip step (`rtts_step`): the round trips at view `m`, given road at every view up to `m`, and round trips before.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone_paths::{open_one, rtts_at};
use crate::lives::*;
use crate::master::*;
use crate::pathed::road;
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
use quic::route::ConnId;

verus! {

/// At view `k` connection `c`, open, is on the path to where the acts of its whole life have it (`master::current_path`; RFC 9000
/// §9.3); or the acts already hold that path to have failed validation (`master::path_failed`) and the server has not yet run the
/// connection's timers: a clock read passes a deadline before the unit that acts on it.
pub open spec fn road_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    let a = whole_of(run, units, k)[j];
    &&& run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec())
    &&& road(run[k], c) == current_path(h, cfg, ls[j], a) || path_failed(h, cfg, ls[j], a, road(run[k], c))
}

/// So of every connection open at a view up to `m`.
#[verifier::opaque]
pub open spec fn road_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_one(run, units, k, c) ==> road_view(h, cfg, ls, run, units, k, c)
}

/// Every path of every connection open at a view up to `m` has the round trip the acts give its address (`gone_paths::rtts_at`,
/// the text of the walk's `rtt_told`).
#[verifier::opaque]
pub open spec fn rtts_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_one(run, units, k, c) ==> rtts_at(h, cfg, ls, run, units, k, c)
}

/// The road step, of every unit of the run.
#[verifier::opaque]
pub open spec fn road_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|m: int| 0 <= m < units.len() && #[trigger] road_upto(h, cfg, ls, run, units, m) && rtts_upto(h, cfg, ls, run, units, m)
        ==> road_upto(h, cfg, ls, run, units, m + 1)
}

/// The round-trip step, of every view.
#[verifier::opaque]
pub open spec fn rtts_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|m: int| 0 <= m <= units.len() && #[trigger] road_upto(h, cfg, ls, run, units, m) && rtts_upto(h, cfg, ls, run, units, m - 1)
        ==> rtts_upto(h, cfg, ls, run, units, m)
}

/// The two steps give both at every view. `road_upto(.., 0)` is the road step's to give too: at the first view there is no slot.
pub proof fn lemma_road_rtts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        road_step(h, cfg, ls, run, units),
        rtts_step(h, cfg, ls, run, units),
        road_upto(h, cfg, ls, run, units, 0),
        0 <= m <= units.len(),
    ensures
        road_upto(h, cfg, ls, run, units, m),
        rtts_upto(h, cfg, ls, run, units, m),
    decreases m,
{
    if m > 0 {
        lemma_road_rtts(h, cfg, ls, run, units, m - 1);
        assert(road_upto(h, cfg, ls, run, units, m)) by {
            reveal(road_step);
            assert(road_upto(h, cfg, ls, run, units, m - 1));
        }
    } else {
        assert(rtts_upto(h, cfg, ls, run, units, -1)) by {
            reveal(rtts_upto);
        }
    }
    reveal(rtts_step);
}

} // verus!
