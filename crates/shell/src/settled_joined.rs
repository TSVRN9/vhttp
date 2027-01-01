//! The joined induction over the run (docs/areas/cl-recpaths.md): from the invariant at view `m` (`settled_run::joined_upto`) to the
//! one at `m + 1`, so that `chal_run::sends_settled` and `rtts_step::dg_left` follow of the road's premise alone (`lemma_joined_run`).
use vstd::prelude::*;

use crate::chal_run::{chals_upto, sends_settled, sends_settled_at};
use crate::chal_live_run::lives_upto;
use crate::exact::*;
use crate::gone_paths::open_one;
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::pathed::road;
use crate::road_upto::{road_step, road_upto, rtts_upto};
use crate::rtts_step::{dg_left, dg_left_at};
use crate::judged_run::unit_at;
use crate::heard_step::heard_ok;
use crate::amps::amps_told;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use crate::home_unit::hears;
use crate::woven::{whole_next, whole_of};
use crate::roads::open_slot;
use quictls::api_spec::qs_link::rx_pkts;
use crate::settled_due::on_path;
use crate::settled_run::{due_at, joined_upto, path_upto, waits_at};
use crate::theorem::*;
use crate::ConnId;

verus! {

/// The act of `b` that opened its `r`th packet, one the first `n` acts do not hold.
proof fn lemma_plains_at(b: Seq<Act>, n: int, r: int) -> (i: int)
    requires
        0 <= n <= b.len(),
        crate::roads::plains(b.take(n)).len() <= r < crate::roads::plains(b).len(),
    ensures
        n <= i < b.len(),
        b[i] is Opened,
        b[i]->Opened_p == crate::roads::plains(b)[r],
    decreases b.len(),
{
    if b.len() == n {
        assert(b.take(n) =~= b);
        0
    } else {
        let c = b.drop_last();
        assert(c.take(n) =~= b.take(n));
        if b.last() is Opened && r == crate::roads::plains(c).len() {
            b.len() - 1
        } else {
            lemma_plains_at(c, n, r)
        }
    }
}

/// A connection left open on a path that cannot be used, from another: it went to `path`, on a packet it had not processed that did
/// more than probe.
#[verifier::spinoff_prover]
proof fn lemma_moved_pick(p: SpecConn, q: SpecConn, path: PathId) -> (r: int)
    requires
        quictls::followed::came_along(p, q, path),
        q.v_phase_spec() is Open,
        q.paths.paths.active_spec() != p.paths.paths.active_spec(),
        !quic::path::usable(q.paths.paths.path(q.paths.paths.active_spec())),
    ensures
        q.paths.paths.active_spec() == path,
        p.rx_log.len() <= r < q.rx_log.len(),
        q.rx_log[r].p.kind is OneRtt,
        !quic::api_spec::conn_paths::frames_probe(q.rx_log[r].p.frames),
{
    reveal(quic::api_spec::followed::rx_followed);
    assert(!quic::path::stays_home(p.paths.paths, q.paths.paths));
    choose|r: int| p.rx_log.len() <= r < q.rx_log.len() && (#[trigger] q.rx_log[r]).p.kind is OneRtt
        && !quic::api_spec::conn_paths::frames_probe(q.rx_log[r].p.frames)
}

/// A packet that `q` processed and `p` had not: the act of `b` past `a` that opened it.
proof fn lemma_new_packet(a: Seq<Act>, b: Seq<Act>, p: SpecConn, q: SpecConn, r: int) -> (i: int)
    requires
        a.is_prefix_of(b),
        crate::roads::plains(a) == rx_pkts(p),
        crate::roads::plains(b) == rx_pkts(q),
        p.rx_log.len() <= r < q.rx_log.len(),
    ensures
        a.len() <= i < b.len(),
        b[i] is Opened,
        b[i]->Opened_p == q.rx_log[r].p,
{
    assert(rx_pkts(p).len() == p.rx_log.len() && rx_pkts(q).len() == q.rx_log.len());
    assert(rx_pkts(q)[r] == q.rx_log[r].p);
    assert(b.take(a.len() as int) =~= a);
    lemma_plains_at(b, a.len() as int, r)
}

/// A packet from `x` that did more than probe, opened at the acts' time with no send after it: `x` has not failed.
proof fn lemma_heard_unfailed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, i: int, x: Addr)
    requires
        0 <= i < b.len(),
        b[i] matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && !probing(p.frames),
        forall|k: int| i <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
        time_of(h, b.take(i + 1)) == time_of(h, b),
    ensures
        !path_failed(h, cfg, l, b, x),
{
    if path_failed(h, cfg, l, b, x) {
        let n = choose|n: int| 0 <= n < b.len() && #[trigger] ask_met(h, b, n, x, false) && {
            let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
            &&& t <= time_of(h, b)
            &&& forall|k: int| n < k < b.len() ==> !#[trigger] ask_met(h, b, k, x, true) && !came_from(h, b, k, x, t)
            &&& !validated(h, b, x) || !carried_full(h, b, x) && ev_data(h[b[n]->Sent_at]).len() >= quic::codes::MIN_INITIAL_DATAGRAM
        };
        let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
        assert(b[n] is Sent);
        assert(n < i);
        assert(!ask_met(h, b, i, x, true));
        assert(came_from(h, b, i, x, t as int));
    }
}

/// A connection open at a view has acts there (`lemma_acts_some`, by the fold's name for them).
#[verifier::spinoff_prover]
proof fn lemma_whole_some(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
    ensures
        whole_of(run, units, m)[led_of(run, units, m).0.who[c]].len() > 0,
{
    hide(server_ok_run);
    crate::met_views::lemma_acts_some(h, cfg, run, units, m, c);
    reveal(crate::chal_dgram::acts_of);
}

/// The act `i` of `b`, past `a`, opened a packet from `x` that did more than probe; past `a` no clock is read and nothing sent.
#[verifier::opaque]
spec fn moved_at(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, i: int, x: Addr) -> bool {
    &&& a.is_prefix_of(b) && a.len() <= i < b.len()
    &&& b[i] matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && !probing(p.frames)
    &&& crate::idled::unmoved(b.skip(a.len() as int))
}

/// `moved_at`, of its parts.
proof fn lemma_moved_here(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, i: int, x: Addr)
    requires
        a.len() <= i < b.len(),
        a.len() <= b.len() && b.take(a.len() as int) == a,
        b[i] matches Act::Opened { at, p, .. } && ev_peer(h[at]) == x && p.kind is OneRtt && !probing(p.frames),
        forall|v: int| a.len() <= v < b.len() ==> !((#[trigger] b[v]) is Sent || b[v] is Tick),
    ensures
        moved_at(h, a, b, i, x),
{
    reveal(moved_at);
    assert(a.is_prefix_of(b));
    assert forall|v: int| 0 <= v < b.skip(a.len() as int).len() implies !(#[trigger] b.skip(a.len() as int)[v] is Tick) && !(b.skip(a.len() as int)[v] is Sent) by {
        assert(b.skip(a.len() as int)[v] == b[a.len() + v]);
    }
}

/// What a unit that heard left in the acts of a connection: `b` goes on from `a` with no send and no clock read, and what it
/// opened is the datagram of `h[ix]`.
#[verifier::opaque]
spec fn unit_acts(a: Seq<Act>, b: Seq<Act>, ix: int) -> bool {
    &&& a.len() <= b.len() && b.take(a.len() as int) == a
    &&& forall|v: int| a.len() <= v < b.len() ==> !((#[trigger] b[v]) is Sent || b[v] is Tick)
    &&& forall|v: int| a.len() <= v < b.len() && (#[trigger] b[v]) is Opened ==> b[v]->Opened_at == ix
}

/// The packets of the acts are those the two connections processed.
#[verifier::opaque]
spec fn unit_logs(a: Seq<Act>, b: Seq<Act>, p: SpecConn, q: SpecConn) -> bool {
    crate::roads::plains(a) == rx_pkts(p) && crate::roads::plains(b) == rx_pkts(q)
}

#[verifier::spinoff_prover]
proof fn lemma_acts_went(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        crate::home_unit::acts_as(w2, crate::exact::acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        hears(old, u, new, c),
    ensures
        unit_acts(fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]], crate::roads::unit_ix(old, u, w, c)),
{
    crate::roads::lemma_new_opened(old, u, new, w, w2, fs, h, c);
    reveal(unit_acts);
}

#[verifier::spinoff_prover]
proof fn lemma_logs_went(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, gs: Seq<Seq<Act>>, c: ConnId)
    requires
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        world_ok(old, w) && world_ok(new, w2),
        crate::heard_step::heard_ok(old, w) && heard_ok(new, w2),
        amps_told(h, old, w) && amps_told(h, new, w2),
        crate::woven::wholes(w.ls, fs),
        crate::woven::wholes(w2.ls, gs),
    ensures
        unit_logs(fs[w.who[c]], gs[w.who[c]], old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    crate::roads::lemma_plains_told(h, cfg, old, w, fs, c);
    crate::roads::lemma_plains_told(h, cfg, new, w2, gs, c);
    reveal(unit_logs);
}

/// The datagram of a unit that heard, and where it came from: what was processed came on `path`, whose address is its sender's.
#[verifier::spinoff_prover]
proof fn lemma_unit_came(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> (path: PathId)
    requires
        unit_at(h, old, u, new, w, w2),
        amps_told(h, old, w) && amps_told(h, new, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        old.slots.contains_key(c),
        hears(old, u, new, c),
        heard_ok(old, w),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quictls::followed::came_along(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, path),
        new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len() ==> ev_peer(h[crate::roads::unit_ix(old, u, w, c)]) == new.slots[c].addrs[path],
{
    assert(old.slots[c].q.h3s.conn.rs is Some) by {
        reveal(crate::amps::amps_told);
        assert(crate::amps::slot_amp(h, old, w, c));
        reveal(crate::amps::amp_told);
    }
    let path = crate::roads::lemma_took_on(h, old, u, new, w, w2, c);
    assert(new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    let ix = crate::roads::unit_ix(old, u, w, c);
    if new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len() {
        assert(h[ix] == new.hist[ix]);
    }
    path
}

#[verifier::spinoff_prover]
proof fn lemma_unit_opened(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId) -> (r: (PathId, int))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram || units[m] is Pump,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() != run[m].slots[c].q.h3s.conn.paths.paths.active_spec(),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let (old, new) = (run[m], run[m + 1]);
            let (p, q) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            &&& unit_acts(whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], r.1)
            &&& unit_logs(whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], p, q)
            &&& quictls::followed::came_along(p, q, r.0)
            &&& q.rx_log.len() > p.rx_log.len() ==> ev_peer(h[r.1]) == new.slots[c].addrs[r.0]
            &&& q.v_phase_spec() is Open
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let fs = whole_of(run, units, m);
    crate::road_dgram::lemma_unit_facts(h, cfg, run, units, m);
    crate::chal_live_run::lemma_both(h, cfg, run, units, m, c);
    assert(old.slots.contains_key(c) && new.slots.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        reveal(open_slot);
    }
    assert(unit_ok(old, u, new) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    if !hears(old, u, new, c) {
        crate::road_joined::lemma_unheard_paths(old, u, new, c);
        assert(false);
    }
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    let j = w.who[c];
    let gs = whole_next(old, u, new, w, w2, fs);
    crate::road_dgram::lemma_whole_step(run, units, m);
    assert(whole_of(run, units, m + 1) == gs);
    let (a, b) = (fs[j], gs[j]);
    let path = lemma_unit_came(h, old, u, new, w, w2, c);
    let ix = crate::roads::unit_ix(old, u, w, c);
    lemma_acts_went(h, old, u, new, w, w2, fs, c);
    lemma_logs_went(h, cfg, old, new, w, w2, fs, gs, c);
    (path, ix)
}

/// ... and of such a unit's facts, that packet.
#[verifier::spinoff_prover]
proof fn lemma_opened_moved(h: Seq<Ev>, new: SpecServer, c: ConnId, a: Seq<Act>, b: Seq<Act>, p: SpecConn, q: SpecConn, path: PathId, ix: int) -> (i: int)
    requires
        unit_acts(a, b, ix),
        unit_logs(a, b, p, q),
        quictls::followed::came_along(p, q, path),
        q.rx_log.len() > p.rx_log.len() ==> ev_peer(h[ix]) == new.slots[c].addrs[path],
        q.v_phase_spec() is Open,
        q.paths.paths.active_spec() != p.paths.paths.active_spec(),
        !quic::path::usable(q.paths.paths.path(q.paths.paths.active_spec())),
    ensures
        moved_at(h, a, b, i, new.slots[c].addrs[q.paths.paths.active_spec()]),
{
    reveal(unit_acts);
    reveal(unit_logs);
    let r = lemma_moved_pick(p, q, path);
    assert(b.take(a.len() as int) =~= a);
    let i = lemma_new_packet(a, b, p, q, r);
    assert(probing(b[i]->Opened_p.frames) == quic::api_spec::conn_paths::frames_probe(b[i]->Opened_p.frames));
    lemma_moved_here(h, a, b, i, new.slots[c].addrs[path]);
    i
}

/// Such a packet among acts that read no clock and send nothing after `a`: its address has not failed.
#[verifier::spinoff_prover]
proof fn lemma_unmoved_unfailed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, i: int, x: Addr)
    requires
        a.len() > 0,
        moved_at(h, a, b, i, x),
    ensures
        !path_failed(h, cfg, l, b, x),
{
    reveal(moved_at);
    crate::came_when::lemma_time_stays(h, a, b, i);
    crate::came_when::lemma_time_stays(h, a, b, b.len() - 1);
    assert(b.take(b.len() as int) =~= b);
    assert forall|k: int| i <= k < b.len() implies !((#[trigger] b[k]) is Sent) by {
        assert(b.skip(a.len() as int)[k - a.len()] == b[k]);
    }
    lemma_heard_unfailed(h, cfg, l, b, i, x);
}

/// So the address of that path has not failed (RFC 9000 §9.3).
#[verifier::spinoff_prover]
proof fn lemma_due_moved(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram || units[m] is Pump,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        led_of(run, units, m).0.who.contains_key(c),
        run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() != run[m].slots[c].q.h3s.conn.paths.paths.active_spec(),
        !quic::path::usable(on_path(run, m + 1, c)),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_both(h, cfg, run, units, m, c);
    lemma_whole_some(h, cfg, run, units, m, c);
    let j = led_of(run, units, m).0.who[c];
    let a = whole_of(run, units, m)[j];
    let (path, ix) = lemma_unit_opened(h, cfg, run, units, m, c);
    let b = whole_of(run, units, m + 1)[j];
    let i = lemma_opened_moved(h, run[m + 1], c, a, b, run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, path, ix);
    lemma_unmoved_unfailed(h, cfg, ls[j], a, b, i, road(run[m + 1], c));
    crate::settled_due::lemma_due_intro(h, cfg, ls, run, units, m + 1, c);
}

/// The waits of a connection's challenges at the next view, by the kind of unit.
#[verifier::spinoff_prover]
proof fn lemma_waits_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        open_one(run, units, m + 1, c),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
    ensures
        waits_at(h, cfg, ls, run, units, m + 1, c),
{
    if !led_of(run, units, m).0.who.contains_key(c) {
        crate::settled_waits::lemma_waits_born(h, cfg, ls, run, units, m, c);
        return;
    }
    crate::chal_live_run::lemma_was(h, cfg, run, units, m, c);
    lemma_at(h, cfg, ls, run, units, m, c);
    match units[m] {
        Unit::Transmit { slot, now } => {
            if slot == c {
                crate::settled_waits::lemma_waits_own(h, cfg, ls, run, units, m, c, now);
            } else {
                crate::settled_waits::lemma_waits_else(h, cfg, ls, run, units, m, c, slot, now);
            }
        },
        _ => {
            crate::settled_waits::lemma_waits_other(h, cfg, ls, run, units, m, c);
        },
    }
}

/// What the joined invariant says of one connection open at view `m`.
#[verifier::spinoff_prover]
proof fn lemma_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        0 <= m,
        joined_upto(h, cfg, ls, run, units, m),
        open_one(run, units, m, c),
    ensures
        due_at(h, cfg, ls, run, units, m, c),
        waits_at(h, cfg, ls, run, units, m, c),
        crate::chal_live_run::lives_at(h, cfg, ls, run, units, m, c),
        crate::chal_run::chals_at(h, cfg, ls, run, units, m, c),
        crate::gone_paths::rtts_at(h, cfg, ls, run, units, m, c),
        crate::road_upto::road_view(h, cfg, ls, run, units, m, c),
{
    reveal(path_upto);
    reveal(lives_upto);
    reveal(chals_upto);
    reveal(rtts_upto);
    reveal(road_upto);
}

/// Another connection's transmit leaves the slot and its acts.
#[verifier::spinoff_prover]
proof fn lemma_due_else(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, e: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] == (Unit::Transmit { slot: e, now }),
        e != c,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        due_at(h, cfg, ls, run, units, m, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    crate::chal_live_run::lemma_else_same(h, cfg, run, units, m, c, e, now);
    lemma_else_clock(h, cfg, run, units, m, e, now);
    reveal(due_at);
}

proof fn lemma_else_clock(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, e: ConnId, now: u64)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] == (Unit::Transmit { slot: e, now }),
    ensures
        run[m + 1].last_now == run[m].last_now,
{
    crate::gone::lemma_unit_of(h, cfg, run, units, m);
}

/// The active path at the next view is settled or its time over, by the kind of unit.
#[verifier::spinoff_prover]
proof fn lemma_due_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        open_one(run, units, m + 1, c),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
        waits_at(h, cfg, ls, run, units, m + 1, c),
        crate::chal_live_run::lives_at(h, cfg, ls, run, units, m + 1, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    if !led_of(run, units, m).0.who.contains_key(c) {
        crate::settled_due::lemma_due_born(h, cfg, ls, run, units, m, c);
        return;
    }
    crate::chal_live_run::lemma_was(h, cfg, run, units, m, c);
    lemma_at(h, cfg, ls, run, units, m, c);
    match units[m] {
        Unit::Transmit { slot, now } => {
            if slot == c {
                crate::settled_due::lemma_due_own(h, cfg, ls, run, units, m, c, now);
            } else {
                lemma_due_else(h, cfg, ls, run, units, m, c, slot, now);
            }
        },
        Unit::Timer { .. } => {
            crate::settled_due::lemma_due_timer(h, cfg, ls, run, units, m, c);
        },
        Unit::Datagram { .. } | Unit::Pump { .. } => {
            if run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() == run[m].slots[c].q.h3s.conn.paths.paths.active_spec()
                || quic::path::usable(on_path(run, m + 1, c)) {
                crate::settled_due::lemma_due_dgram(h, cfg, ls, run, units, m, c);
            } else {
                lemma_due_moved(h, cfg, ls, run, units, m, c);
            }
        },
        _ => {
            crate::settled_due::lemma_due_quiet(h, cfg, ls, run, units, m, c);
        },
    }
}

/// The last part of the invariant, of one connection at the next view.
#[verifier::spinoff_prover]
proof fn lemma_path_one(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
        lives_upto(h, cfg, ls, run, units, m + 1),
        open_one(run, units, m + 1, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
{
    assert(crate::chal_live_run::lives_at(h, cfg, ls, run, units, m + 1, c)) by {
        reveal(lives_upto);
    }
    lemma_waits_next(h, cfg, ls, run, units, m, c);
    lemma_due_next(h, cfg, ls, run, units, m, c);
}

/// An invariant of each open connection up to a view, and at the next.
#[verifier::spinoff_prover]
proof fn lemma_path_add(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        path_upto(h, cfg, ls, run, units, m),
        forall|c: ConnId| #[trigger] open_one(run, units, m + 1, c) ==> due_at(h, cfg, ls, run, units, m + 1, c)
            && waits_at(h, cfg, ls, run, units, m + 1, c),
    ensures
        path_upto(h, cfg, ls, run, units, m + 1),
{
    reveal(path_upto);
}

/// The last part of the invariant, one view on.
#[verifier::spinoff_prover]
proof fn lemma_path_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
        lives_upto(h, cfg, ls, run, units, m + 1),
    ensures
        path_upto(h, cfg, ls, run, units, m + 1),
{
    assert forall|c: ConnId| #[trigger] open_one(run, units, m + 1, c) implies due_at(h, cfg, ls, run, units, m + 1, c)
        && waits_at(h, cfg, ls, run, units, m + 1, c) by {
        lemma_path_one(h, cfg, ls, run, units, m, c);
    }
    lemma_path_add(h, cfg, ls, run, units, m);
}

/// The round trips, one view on, by the delivered datagrams of the units before it.
#[verifier::spinoff_prover]
proof fn lemma_rtts_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
        road_upto(h, cfg, ls, run, units, m + 1),
    ensures
        rtts_upto(h, cfg, ls, run, units, m + 1),
{
    crate::paths_cases::lemma_open_carried(h, cfg, ls, run, units);
    assert(crate::paths_all::open_carried_upto(h, cfg, ls, run, units, units.len() as int)) by {
        reveal(crate::paths_all::open_carried);
        reveal(crate::paths_all::open_carried_upto);
    }
    assert forall|i: int| 0 <= i < m + 1 implies #[trigger] dg_left_at(h, cfg, ls, run, units, i) by {
        crate::settled_run::lemma_path_less(h, cfg, ls, run, units, i, m);
        crate::settled_run::lemma_settled_dg(h, cfg, ls, run, units, i);
    }
    crate::rtts_step::lemma_rtts_next(h, cfg, ls, run, units, m + 1);
}

/// The joined invariant, one view on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_joined_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
    ensures
        joined_upto(h, cfg, ls, run, units, m + 1),
{
    crate::road_joined::lemma_road_on(h, cfg, ls, run, units, m);
    crate::settled_run::lemma_settled_sent(h, cfg, ls, run, units, m);
    crate::chal_run::lemma_chals_step(h, cfg, ls, run, units, m);
    crate::chal_live_run::lemma_lives_step(h, cfg, ls, run, units, m);
    lemma_rtts_on(h, cfg, ls, run, units, m);
    lemma_path_next(h, cfg, ls, run, units, m);
}

/// At the first view no connection is open.
#[verifier::spinoff_prover]
proof fn lemma_joined_first(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        joined_upto(h, cfg, ls, run, units, 0),
{
    assert forall|c: ConnId| !#[trigger] open_one(run, units, 0, c) by {}
    reveal(road_upto);
    reveal(rtts_upto);
    reveal(chals_upto);
    reveal(lives_upto);
    reveal(path_upto);
}

proof fn lemma_joined_to(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m <= units.len(),
    ensures
        joined_upto(h, cfg, ls, run, units, m),
    decreases m,
{
    hide(server_ok_run);
    if m == 0 {
        lemma_joined_first(h, cfg, ls, run, units);
    } else {
        lemma_joined_to(h, cfg, ls, run, units, m - 1);
        lemma_joined_next(h, cfg, ls, run, units, m - 1);
    }
}

/// So every unit takes the road with it (`road_upto::road_step`), from the first view on.
pub(crate) proof fn lemma_joined_roads(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
    ensures
        road_step(h, cfg, ls, run, units),
        road_upto(h, cfg, ls, run, units, 0),
{
    hide(server_ok_run);
    assert forall|m: int| 0 <= m < units.len() implies #[trigger] road_upto(h, cfg, ls, run, units, m + 1) by {
        lemma_joined_to(h, cfg, ls, run, units, m + 1);
    }
    assert(road_upto(h, cfg, ls, run, units, 0)) by {
        lemma_joined_to(h, cfg, ls, run, units, 0);
    }
    assert(road_step(h, cfg, ls, run, units)) by {
        reveal(road_step);
    }
}

/// So the sends are settled and what is named of the delivered datagrams follows.
pub(crate) proof fn lemma_joined_run(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
    ensures
        sends_settled(h, cfg, ls, run, units),
        dg_left(h, cfg, ls, run, units),
{
    lemma_joined_to(h, cfg, ls, run, units, units.len() as int);
    crate::settled_run::lemma_joined_gives(h, cfg, ls, run, units);
}

} // verus!
