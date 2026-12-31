//! The road and the views' round trips, together (row mm-path-act item 4; docs/areas/cl-recpaths5.md). Neither is proved alone: the
//! server drops a path that failed validation at a deadline its own estimates gave, and its estimates are the acts' only if every
//! earlier packet went where the acts say. So two steps, each given the other up to where it needs it, and one induction
//! (`lemma_road_rtts`):
//! - the road step (`road_step`): the road at view `m + 1`, given road and round trips at every view up to `m`;
//! - the round-trip step (`rtts_step`): the round trips at view `m`, given road at every view up to `m`, and round trips before.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]

use crate::exact::*;
use crate::gone_idle::lemma_strip_head;
use crate::gone_paths::{open_one, rtts_at};
use crate::home::{homebody, lemma_home_path};
use crate::home_rtt::{at_home, stayed};
use crate::home_unit::acts_as;
use crate::idled::{idled_at, lemma_idled};
use crate::judged_run::*;
use crate::pathed::*;
use crate::strip::*;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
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

/// What was answered stays so as the life goes on.
pub(crate) proof fn lemma_answered_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr, full: bool)
    requires
        a.is_prefix_of(b),
        answered_in(h, a, to, full),
    ensures
        answered_in(h, b, to, full),
{
    reveal(answered_in);
    let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h,
        a.take(i), to, d, full);
    assert(b[i] == a[i] && b.take(i) =~= a.take(i));
    assert(answered_by(b[i], d));
}

/// A data that counts as sent to `to` is in a PATH_CHALLENGE that went there.
pub(crate) proof fn lemma_asks_frames(h: Seq<Ev>, a: Seq<Act>, to: Addr, k: int)
    requires
        0 <= k < asks_sent_to(h, a, to).len(),
    ensures
        crate::amps::asked_to(h, a, asks_sent_to(h, a, to)[k].0, to),
    decreases a.len(),
{
    let q = a.drop_last();
    let d = asks_sent_to(h, a, to)[k].0;
    assert(q.is_prefix_of(a));
    if k < asks_sent_to(h, q, to).len() {
        assert(asks_sent_to(h, a, to)[k] == asks_sent_to(h, q, to)[k]);
        lemma_asks_frames(h, q, to, k);
        crate::amps::lemma_more_acts(h, q, a, to);
    } else {
        let at = a.last()->Sent_at;
        let fs = frames_of(ev_now(h[at]), to, a.last()->Sent_ps);
        let j = lemma_asks_from(fs, ev_data(h[at]).len() >= 1200, k - asks_sent_to(h, q, to).len());
        lemma_frames_of_peer(ev_now(h[at]), to, a.last()->Sent_ps, j);
        assert(frames_out(h, a) =~= frames_out(h, q) + fs);
        let n = frames_out(h, q).len() + j;
        assert(frames_out(h, a)[n] == fs[j]);
    }
}

proof fn lemma_asks_from(fs: Seq<Fr>, full: bool, k: int) -> (j: int)
    requires
        0 <= k < asks_in(fs, full).len(),
    ensures
        0 <= j < fs.len(),
        fs[j].f == quic::frame::SpecFrame::PathChallenge(asks_in(fs, full)[k].0),
    decreases fs.len(),
{
    let q = fs.drop_last();
    if k < asks_in(q, full).len() {
        assert(asks_in(fs, full)[k] == asks_in(q, full)[k]);
        let j = lemma_asks_from(q, full, k);
        assert(fs[j] == q[j]);
        j
    } else {
        fs.len() - 1
    }
}

proof fn lemma_frames_of_peer(now: u64, to: Addr, ps: Seq<quic::datagram::SpecOutPacket>, j: int)
    requires
        0 <= j < frames_of(now, to, ps).len(),
    ensures
        frames_of(now, to, ps)[j].peer == to,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        if j < frames_of(now, to, q).len() {
            lemma_frames_of_peer(now, to, q, j);
        }
    }
}

/// An act that sends nothing adds no challenge.
pub(crate) proof fn lemma_asks_flat(h: Seq<Ev>, a: Seq<Act>, e: Act)
    requires
        !(e is Sent),
    ensures
        forall|to: Addr| #[trigger] asks_sent_to(h, a.push(e), to) == asks_sent_to(h, a, to),
{
    assert(a.push(e).drop_last() =~= a);
    assert forall|to: Addr| #[trigger] asks_sent_to(h, a.push(e), to) == asks_sent_to(h, a, to) by {
        assert(asks_sent_to(h, a.push(e), to) =~= asks_sent_to(h, a, to));
    }
}

/// An act more answers what was answered, and what it opened of its own that counted by then.
pub(crate) proof fn lemma_answered_push(h: Seq<Ev>, a: Seq<Act>, e: Act, to: Addr, full: bool)
    ensures
        answered_in(h, a.push(e), to, full) <==> answered_in(h, a, to, full) || exists|d: Seq<u8>| #[trigger] answered_by(e, d) && answer_counts(h, a,
            to, d, full),
{
    reveal(answered_in);
    let b = a.push(e);
    assert(b.take(a.len() as int) =~= a);
    if answered_in(h, a, to, full) {
        let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h,
            a.take(i), to, d, full);
        assert(b[i] == a[i] && b.take(i) =~= a.take(i));
        assert(answered_by(b[i], d));
    }
    if exists|d: Seq<u8>| #[trigger] answered_by(e, d) && answer_counts(h, a, to, d, full) {
        let d = choose|d: Seq<u8>| #[trigger] answered_by(e, d) && answer_counts(h, a, to, d, full);
        assert(answered_by(b[a.len() as int], d));
    }
    if answered_in(h, b, to, full) {
        let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(b[i], d)] 0 <= i < b.len() && answered_by(b[i], d) && answer_counts(h,
            b.take(i), to, d, full);
        if i < a.len() {
            assert(b[i] == a[i] && b.take(i) =~= a.take(i));
            assert(answered_by(a[i], d));
        } else {
            assert(answered_by(e, d));
        }
    }
}

/// An act that opens nothing answers no challenge.
pub(crate) proof fn lemma_answered_unopened(h: Seq<Ev>, a: Seq<Act>, e: Act, to: Addr, full: bool)
    requires
        !(e is Opened),
    ensures
        answered_in(h, a.push(e), to, full) == answered_in(h, a, to, full),
{
    reveal(answered_in);
    let b = a.push(e);
    if answered_in(h, a, to, full) {
        let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(a[i], d)] 0 <= i < a.len() && answered_by(a[i], d) && answer_counts(h,
            a.take(i), to, d, full);
        assert(b[i] == a[i] && b.take(i) =~= a.take(i));
        assert(answered_by(b[i], d));
    }
    if answered_in(h, b, to, full) {
        let (i, d) = choose|i: int, d: Seq<u8>| #![trigger answered_by(b[i], d)] 0 <= i < b.len() && answered_by(b[i], d) && answer_counts(h,
            b.take(i), to, d, full);
        assert(i < a.len());
        assert(b[i] == a[i] && b.take(i) =~= a.take(i));
        assert(answered_by(a[i], d));
    }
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
    lemma_answered_unopened(h, p, Act::Tick { at }, x, false);
    lemma_answered_unopened(h, p, Act::Tick { at }, x, true);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] a[i] == b[i] by {}
    assert(a[b.len() as int] == (Act::Tick { at }));
    if validated(h, b, x) {
        if !answered_in(h, p, x, false) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        }
    }
    if validated(h, a, x) && !answered_in(h, q, x, false) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
            && ev_peer(h[at]) == x);
        assert(a[i] == b[i]);
    }
    if carried_full(h, a, x) {
        if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
                && ev_peer(h[at]) == x);
            assert(a[i] == b[i]);
        }
    }
}

/// No act after the challenge that act `n` sent says more of it for the tick.
proof fn lemma_tick_silent(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, at: int, x: Addr, i: int, t: int)
    requires
        a == b.push(Act::Tick { at }),
        0 <= i < a.len(),
        i < b.len() ==> !challenged(h, b, i, x, true) && !came_from(h, b, i, x, t),
    ensures
        !challenged(h, a, i, x, true),
        !came_from(h, a, i, x, t),
{
    lemma_tick_frames(h, b, at, x);
    if i < b.len() {
        assert(a[i] == b[i] && a.take(i + 1) =~= b.take(i + 1));
    } else {
        assert(a[i] == (Act::Tick { at }));
    }
}

/// The challenge of act `n` to `x` is one `path_failed` goes by.
#[verifier::opaque]
pub(crate) open spec fn failed_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len()
    &&& challenged(h, a, n, x, false)
    &&& waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a)
    &&& forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(
        h,
        a,
        i,
        x,
        waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x),
    )
    &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
}

pub(crate) proof fn lemma_failed_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n < a.len(),
        challenged(h, a, n, x, false),
        ({
            let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            &&& t <= time_of(h, a)
            &&& forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)
            &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
        }),
    ensures
        failed_by(h, cfg, l, a, n, x),
{
    reveal(failed_by);
}

pub(crate) proof fn lemma_failed_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        failed_by(h, cfg, l, a, n, x),
    ensures
        path_failed(h, cfg, l, a, x),
{
    reveal(failed_by);
    assert(challenged(h, a, n, x, false));
}

/// ... and goes by it a tick later.
proof fn lemma_failed_tick(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int, x: Addr, n: int)
    requires
        failed_by(h, cfg, l, b, n, x),
        time_of(h, b) <= ev_now(h[at]),
    ensures
        failed_by(h, cfg, l, b.push(Act::Tick { at }), n, x),
{
    reveal(failed_by);
    let a = b.push(Act::Tick { at });
    let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
    assert(a.drop_last() =~= b);
    assert(a[n] == b[n] && a.take(n) =~= b.take(n));
    assert(time_of(h, a) == ev_now(h[at]));
    lemma_tick_frames(h, b, at, x);
    lemma_tick_valid(h, b, at, x);
    assert(challenged(h, a, n, x, false));
    assert forall|i: int| n < i < a.len() implies !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t) by {
        if i < b.len() {
            assert(!challenged(h, b, i, x, true));
        }
        lemma_tick_silent(h, b, a, at, x, i, t);
    }
}

/// A path that had failed validation has failed it a tick later.
#[verifier::spinoff_prover]
proof fn lemma_tick_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int, x: Addr)
    requires
        path_failed(h, cfg, l, b, x),
        time_of(h, b) <= ev_now(h[at]),
    ensures
        path_failed(h, cfg, l, b.push(Act::Tick { at }), x),
{
    if !path_failed(h, cfg, l, b.push(Act::Tick { at }), x) {
        assert forall|n: int| 0 <= n < b.len() && #[trigger] challenged(h, b, n, x, false) && {
            let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
            &&& t <= time_of(h, b)
            &&& forall|i: int| n < i < b.len() ==> !#[trigger] challenged(h, b, i, x, true) && !came_from(h, b, i, x, t)
            &&& !validated(h, b, x) || !carried_full(h, b, x) && ev_data(h[b[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
        } implies false by {
            lemma_failed_is(h, cfg, l, b, n, x);
            lemma_failed_tick(h, cfg, l, b, at, x, n);
            lemma_failed_to(h, cfg, l, b.push(Act::Tick { at }), n, x);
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

/// No step ran, so the acts are put as they came.
proof fn lemma_woven_stepless(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>)
    ensures
        woven(r, addrs, tx, r.steps.len() as int, b, xs) == put_all(b, xs),
{
    let o = r.steps.len() as int;
    assert forall|n: int| #[trigger] stop(r, tx, o, xs, n) == o by {}
    lemma_weave_stepless(r, addrs, tx, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
    assert(run_acts(r, addrs, o, o) =~= Seq::<Act>::empty());
    assert(put_all(b, xs) + Seq::<Act>::empty() =~= put_all(b, xs));
}

proof fn lemma_weave_stepless(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        weave(r, addrs, tx, r.steps.len() as int, b, xs, n) == put_all(b, xs.take(n)),
    decreases n,
{
    let o = r.steps.len() as int;
    assert forall|m: int| #[trigger] stop(r, tx, o, xs, m) == o by {}
    assert(run_acts(r, addrs, o, o) =~= Seq::<Act>::empty());
    assert forall|c: Seq<Act>| #[trigger] join(c, Seq::<Act>::empty()) == c by {
        assert(c + Seq::<Act>::empty() =~= c);
    }
    if n > 0 {
        lemma_weave_stepless(r, addrs, tx, b, xs, n - 1);
        assert(xs.take(n).drop_last() =~= xs.take(n - 1));
        assert(xs.take(n).last() == xs[n - 1]);
    } else {
        assert(xs.take(0) =~= Seq::<Act>::empty());
    }
}

/// A tick at the end of the acts opens nothing, so the connection's path says nothing new.
proof fn lemma_tick_unpathed(h: Seq<Ev>, b: Seq<Act>, at: int, to: Addr)
    ensures
        pathed(h, b.push(Act::Tick { at }), b.len() as int, to, to) == b.push(Act::Tick { at }),
        pathed(h, b, b.len() as int, to, to) == b,
{
    let a = b.push(Act::Tick { at });
    assert(a[a.len() - 1] == (Act::Tick { at }));
    lemma_last_opened(a, b.len() as int);
    lemma_last_opened(b, b.len() as int);
    reveal(pathed);
}

/// The acts after the unit, from what it put.
#[verifier::spinoff_prover]
proof fn lemma_seen_whole(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        crate::roads::road_facts(h, old, u, new, w, w2, fs),
        u is Observe,
        new.slots == old.slots,
        acts_as(w2, moved_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].addrs.contains_key(old.slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        ({
            let j = w.who[c];
            let at = old.hist.len() as int;
            let a = whole_next(old, u, new, w, w2, fs)[j];
            a == fs[j] || u->e is Clock && a == fs[j].push(Act::Tick { at })
        }),
{
    let j = w.who[c];
    let at = old.hist.len() as int;
    let b = fs[j];
    let n = w.ls[j].acts.len() as int;
    let tick = Act::Tick { at };
    let xs = w2.ls[j].acts.skip(n);
    let g = moved_next(old, u, new, w);
    let ticks = u->e is Clock && !over(w.ls[j]);
    assert(g.ls.len() == w.ls.len() && g.ls[j] == (if ticks { more(w.ls[j], seq![tick]) } else { w.ls[j] })) by {
        reveal(moved_next);
    }
    assert(w2.ls[j].acts == g.ls[j].acts);
    let a = put_all(b, xs);
    if !ticks {
        assert(xs =~= Seq::<Act>::empty());
        assert(a == b);
    } else {
        assert(xs =~= seq![tick]);
        assert(xs.drop_last() =~= Seq::<Act>::empty());
        assert(put_all(b, xs.drop_last()) == b);
        assert(a == b.push(tick));
    }
    assert(unit_at(h, old, u, new, w, w2)) by {
        reveal(crate::roads::road_facts);
    }
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_woven_stepless(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, false, b, xs);
    lemma_tick_unpathed(new.hist, b, at, road(old, c));
}

/// An observed event leaves the slots as they were, and its event stands next in the history.
#[verifier::spinoff_prover]
proof fn lemma_seen_slots(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        crate::roads::road_facts(h, old, u, new, w, w2, fs),
        unit_ok(old, u, new),
        u is Observe,
    ensures
        new.slots == old.slots,
        0 <= old.hist.len() < h.len(),
        u->e is Clock ==> old.last_now <= ev_now(h[old.hist.len() as int]),
{
    let e = u->e;
    lemma_observed(old, u, new);
    assert(new.hist.is_prefix_of(h)) by {
        reveal(crate::roads::road_facts);
        reveal(unit_at);
    }
    let at = old.hist.len() as int;
    assert(new.hist == old.hist.push(e));
    assert(h.take(new.hist.len() as int)[at] == h[at]);
}

proof fn lemma_observed(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        u is Observe,
    ensures
        observe_ok(old, u->e, new),
{
}

/// ... and who leads what.
#[verifier::spinoff_prover]
proof fn lemma_seen_who(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        0 <= k < units.len(),
        units[k] is Observe,
    ensures
        led_of(run, units, k + 1).0.who == led_of(run, units, k).0.who,
        led_of(run, units, k + 1).0.ls.len() == led_of(run, units, k).0.ls.len(),
        acts_as(led_of(run, units, k + 1).0, moved_next(run[k], units[k], run[k + 1], led_of(run, units, k).0)),
{
    let w = led_of(run, units, k).0;
    let g = moved_next(run[k], units[k], run[k + 1], w);
    crate::roads::lemma_next_of(run, units, k);
    assert(g == (if units[k]->e is Clock { tick_next(run[k], w) } else { w })) by {
        reveal(moved_next);
    }
    assert(acts_next(run[k], units[k], run[k + 1], w) == g) by {
        reveal(acts_next);
    }
}

/// Connection `c`, open after an observed event, was open before it, in the same slot and leading the same life.
#[verifier::spinoff_prover]
proof fn lemma_seen_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Observe,
        open_one(run, units, k + 1, c),
    ensures
        open_one(run, units, k, c),
        run[k + 1].slots == run[k].slots,
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        0 <= run[k].hist.len() < h.len(),
        units[k]->e is Clock ==> run[k].last_now <= ev_now(h[run[k].hist.len() as int]),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    crate::away::lemma_unit_in(h, cfg, run, units, k);
    crate::roads::lemma_road_facts(h, cfg, run, units, k);
    lemma_seen_slots(h, old, u, new, w, w2, whole_of(run, units, k));
    lemma_seen_who(run, units, k);
}

/// ... and its acts are those it had, or those and the tick.
#[verifier::spinoff_prover]
proof fn lemma_seen_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Observe,
        open_one(run, units, k + 1, c),
        open_one(run, units, k, c),
        run[k + 1].slots == run[k].slots,
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let b = whole_of(run, units, k)[j];
            let a = whole_of(run, units, k + 1)[j];
            a == b || units[k]->e is Clock && a == b.push(Act::Tick { at: run[k].hist.len() as int })
        }),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let fs = whole_of(run, units, k);
    crate::roads::lemma_road_facts(h, cfg, run, units, k);
    lemma_seen_who(run, units, k);
    lemma_seen_led(h, old, u, new, w, w2, fs, c);
    lemma_seen_whole(h, old, u, new, w, w2, fs, c);
}

/// A slot that has an open connection leads a life that is not over.
#[verifier::spinoff_prover]
proof fn lemma_seen_led(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        crate::roads::road_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c),
    ensures
        old.slots.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
{
    assert(world_ok(old, w)) by {
        reveal(crate::roads::road_facts);
        reveal(unit_at);
    }
    assert(w.who.dom().contains(c));
}

/// The road step, of an observed event: a clock read ticks, the others (random bytes, the DF result, the stop) add no act.
#[verifier::spinoff_prover]
pub proof fn lemma_road_observe(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Observe,
        open_one(run, units, k + 1, c),
        open_one(run, units, k, c) ==> road_view(h, cfg, ls, run, units, k, c),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    lemma_seen_open(h, cfg, run, units, k, c);
    assert(open_one(run, units, k, c));
    lemma_seen_addr(h, cfg, ls, run, units, k, c);
    lemma_seen_acts(h, cfg, run, units, k, c);
    lemma_seen_time(h, cfg, run, units, k, c);
    let j = led_of(run, units, k).0.who[c];
    lemma_seen_view(h, cfg, ls, run, units, k, c, j);
}

/// The acts of an open connection are no later than the server's last clock read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_seen_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
    ensures
        ({
            let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
            let j = w.who[c];
            &&& 0 <= j < w.ls.len()
            &&& fs[j].len() > 0
            &&& time_of(h, fs[j]) == run[k].last_now
        }),
{
    let w = led_of(run, units, k).0;
    let fs = whole_of(run, units, k);
    let j = w.who[c];
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_idled(h, cfg, run, units, k);
    assert(0 <= j < w.ls.len()) by {
        assert(world_ok(run[k], w));
    }
    assert(w.ls[j].acts.len() > 0) by {
        assert(world_ok(run[k], w));
        assert(ticks_ok(run[k].hist, w.ls[j]));
    }
    assert(wholes(w.ls, fs));
    assert(strip(fs[j]) == strip(w.ls[j].acts) && starts(fs[j])) by {
        reveal(wholes);
    }
    assert(time_of(h, w.ls[j].acts) == run[k].last_now && starts(w.ls[j].acts)) by {
        reveal(idled_at);
        assert(w.who.contains_key(c));
        assert(ticks_ok(run[k].hist, w.ls[j])) by {
            reveal(world_ok);
        }
    }
    lemma_time_stripped(h, fs[j], w.ls[j].acts);
}

/// The acts without recovery's say the same time, and are no fewer.
#[verifier::spinoff_prover]
proof fn lemma_time_stripped(h: Seq<Ev>, f: Seq<Act>, a: Seq<Act>)
    requires
        strip(f) == strip(a),
        starts(f),
        starts(a),
        a.len() > 0,
    ensures
        f.len() > 0,
        time_of(h, f) == time_of(h, a),
{
    lemma_strip_head(a);
    lemma_strip_head(f);
    lemma_blind(h, f);
    lemma_blind(h, a);
}

/// The slot of an open connection that `road_view` holds of has its active path's address.
proof fn lemma_seen_addr(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        road_view(h, cfg, ls, run, units, k, c),
    ensures
        run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
{
}

/// The step, from what the unit did and nothing else of the run.
#[verifier::spinoff_prover]
proof fn lemma_seen_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        0 <= k < units.len(),
        j == led_of(run, units, k).0.who[c],
        led_of(run, units, k + 1).0.who[c] == j,
        run[k + 1].slots == run[k].slots,
        road_view(h, cfg, ls, run, units, k, c),
        whole_of(run, units, k)[j].len() > 0,
        whole_of(run, units, k + 1)[j] == whole_of(run, units, k)[j] || whole_of(run, units, k + 1)[j] == whole_of(run, units, k)[j].push(
            Act::Tick { at: run[k].hist.len() as int },
        ) && time_of(h, whole_of(run, units, k)[j]) <= ev_now(h[run[k].hist.len() as int]),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    let at = run[k].hist.len() as int;
    let b = whole_of(run, units, k)[j];
    let a = whole_of(run, units, k + 1)[j];
    let x = road(run[k], c);
    assert(road(run[k + 1], c) == x);
    if a != b {
        lemma_tick_road(h, cfg, ls[j], b, at, x);
    }
}

/// A connection whose client stayed at `x` is at `x`, and so are the acts: whatever unit made the view, its birth among them.
#[verifier::spinoff_prover]
pub proof fn lemma_road_stayed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        run[k].slots[c].q.h3s.conn.paths.paths.has(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        road_view(h, cfg, ls, run, units, k, c),
{
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let a = whole_of(run, units, k)[j];
    lemma_stayed_current(h, cfg, run, units, k, c, x, ls[j]);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    let q = run[k].slots[c].q.h3s.conn.paths.paths.active_spec();
    assert(run[k].slots.contains_key(c)) by {
        assert(world_ok(run[k], w));
        assert(w.who.dom().contains(c));
    }
    lemma_active_address(h, cfg, run, units, k, c);
    crate::amps_named::lemma_view_hist(h, cfg, run, units, k);
    let at = lemma_address_came(h, cfg, run, units, k, c, q);
    lemma_came_stayed(h, run[k].hist, w, w.who[c], at, run[k].slots[c].addrs[q], x);
}

/// The acts of such a life say `x`.
#[verifier::spinoff_prover]
proof fn lemma_stayed_current(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, l: Life)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        current_path(h, cfg, l, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) == x,
{
    let w = led_of(run, units, k).0;
    let fs = whole_of(run, units, k);
    let j = w.who[c];
    let a = fs[j];
    lemma_seen_time(h, cfg, run, units, k, c);
    crate::home_rtt::lemma_at_home(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    assert(homebody(h, a, x)) by {
        reveal(at_home);
        reveal(wholes);
        assert(stayed(h, w, j, x));
    }
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_first_of(h, run, units, k, c, a);
    }
    lemma_home_path(h, cfg, l, a, x);
}

/// A life begins with a packet received, and so do its whole acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_of(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>)
    requires
        world_ok(run[k], led_of(run, units, k).0),
        wholes(led_of(run, units, k).0.ls, whole_of(run, units, k)),
        led_of(run, units, k).0.who.contains_key(c),
        a == whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
    ensures
        a.len() > 0 ==> a[0] is Opened || a[0] is Refused,
{
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let b = w.ls[j].acts;
    assert(ticks_ok(run[k].hist, w.ls[j]));
    assert(strip(a) == strip(b) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(b));
    if a.len() > 0 && b.len() > 0 {
        lemma_strip_head(a);
        lemma_strip_head(b);
        assert(blank(a[0]) == blank(b[0]));
    } else if a.len() > 0 {
        assert(ticks_ok(run[k].hist, w.ls[j]));
    }
}

/// The slot of an open connection has an address for its active path.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_active_address(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.paths.paths.has(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
{
    let s = run[k].slots[c];
    let q = s.q.h3s.conn.paths.paths.active_spec();
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    assert(crate::slot_paths::slot_on_paths(s)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
    quic::api_spec::conn_paths::lemma_conn_paths(s.q.h3s.conn);
    assert(s.addrs.dom().contains(q));
}

/// A datagram of its life's came from each address that a slot holds.
#[verifier::spinoff_prover]
proof fn lemma_address_came(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, q: PathId) -> (at: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].addrs.contains_key(q),
    ensures
        road_came(run[k].hist, led_of(run, units, k).0, led_of(run, units, k).0.who[c], at, run[k].slots[c].addrs[q]),
{
    hide(led_of);
    let w = led_of(run, units, k).0;
    let s = run[k].slots[c];
    crate::pathed::lemma_roads_upto(h, cfg, run, units, k);
    assert(exists|at: int| #[trigger] road_came(run[k].hist, w, w.who[c], at, s.addrs[q])) by {
        reveal(roads_known);
    }
    choose|at: int| #[trigger] road_came(run[k].hist, w, w.who[c], at, s.addrs[q])
}

/// Where the life's datagrams all came from `x`, such a one did.
proof fn lemma_came_stayed(h: Seq<Ev>, s: Seq<Ev>, w: World, j: int, at: int, y: Addr, x: Addr)
    requires
        road_came(s, w, j, at, y),
        stayed(h, w, j, x),
        s.is_prefix_of(h),
    ensures
        y == x,
{
    assert(h.take(s.len() as int)[at] == h[at]);
    assert(w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv);
    reveal(stayed);
}

} // verus!
