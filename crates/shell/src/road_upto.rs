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
use quic::codes::MIN_INITIAL_DATAGRAM;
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

/// A tick says nothing of frames.
proof fn lemma_tick_frames(h: Seq<Ev>, b: Seq<Act>, at: int, x: Addr)
    ensures
        frames_in(h, b.push(Act::Tick { at })) == frames_in(h, b),
        frames_out(h, b.push(Act::Tick { at })) == frames_out(h, b),
        since_drop(b.push(Act::Tick { at }), x) == since_drop(b, x).push(Act::Tick { at }),
{
    let a = b.push(Act::Tick { at });
    assert(a.drop_last() =~= b);
    assert(frames_in(h, a) =~= frames_in(h, b));
    assert(frames_out(h, a) =~= frames_out(h, b));
}

/// Nor does it validate an address, or carry 1200 bytes to one.
proof fn lemma_tick_valid(h: Seq<Ev>, b: Seq<Act>, at: int, x: Addr)
    ensures
        validated(h, b.push(Act::Tick { at }), x) == validated(h, b, x),
        carried_full(h, b.push(Act::Tick { at }), x) ==> carried_full(h, b, x),
{
    let a = b.push(Act::Tick { at });
    let (p, q) = (since_drop(b, x), since_drop(a, x));
    lemma_tick_frames(h, b, at, x);
    lemma_tick_frames(h, p, at, x);
    assert(answered_in(h, q, x) == answered_in(h, p, x));
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] a[i] == b[i] by {}
    assert(a[b.len() as int] == (Act::Tick { at }));
    if validated(h, b, x) {
        if !answered_in(h, p, x) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        }
    }
    if validated(h, a, x) && !answered_in(h, q, x) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
            && ev_peer(h[at]) == x);
        assert(a[i] == b[i]);
    }
    if carried_full(h, a, x) {
        if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        } else {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] challenged(h, a, i, x, true) && ev_data(h[a[i]->Sent_at]).len() >= 1200
                && forall|m: int| i < m < a.len() ==> #[trigger] a[m] != (Act::Dropped { to: x });
            assert(challenged(h, a, i, x, true));
            assert(a[i] == b[i]);
            assert(challenged(h, b, i, x, true));
            assert forall|m: int| i < m < b.len() implies #[trigger] b[m] != (Act::Dropped { to: x }) by {
                assert(a[m] == b[m]);
            }
        }
    }
}

/// A path that had failed validation has failed it a tick later.
proof fn lemma_tick_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int, x: Addr)
    requires
        path_failed(h, cfg, l, b, x),
        time_of(h, b) <= ev_now(h[at]),
    ensures
        path_failed(h, cfg, l, b.push(Act::Tick { at }), x),
{
    let a = b.push(Act::Tick { at });
    let n = choose|n: int| 0 <= n < b.len() && #[trigger] challenged(h, b, n, x, false) && {
        let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
        &&& t <= time_of(h, b)
        &&& forall|i: int| n < i < b.len() ==> !#[trigger] challenged(h, b, i, x, true) && !came_from(h, b, i, x, t)
        &&& !validated(h, b, x) || !carried_full(h, b, x) && ev_data(h[b[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
    };
    let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
    assert(a.drop_last() =~= b);
    assert(a[n] == b[n] && a.take(n) =~= b.take(n));
    assert(time_of(h, a) == ev_now(h[at]));
    lemma_tick_frames(h, b, at, x);
    lemma_tick_valid(h, b, at, x);
    assert(challenged(h, a, n, x, false));
    assert forall|i: int| n < i < a.len() implies !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t) by {
        if i < b.len() {
            assert(a[i] == b[i] && a.take(i + 1) =~= b.take(i + 1));
            assert(!challenged(h, b, i, x, true));
        } else {
            assert(a[i] == (Act::Tick { at }));
        }
    }
}

/// A clock read that only ticks leaves a connection that stands where it stood.
pub proof fn lemma_tick_road(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int, x: Addr)
    requires
        b.len() > 0,
        time_of(h, b) <= ev_now(h[at]),
        x == current_path(h, cfg, l, b) || path_failed(h, cfg, l, b, x),
    ensures
        x == current_path(h, cfg, l, b.push(Act::Tick { at })) || path_failed(h, cfg, l, b.push(Act::Tick { at }), x),
{
    let a = b.push(Act::Tick { at });
    assert(a.drop_last() =~= b);
    assert(a.last() == (Act::Tick { at }));
    if path_failed(h, cfg, l, b, x) {
        lemma_tick_failed(h, cfg, l, b, at, x);
    }
}

} // verus!
