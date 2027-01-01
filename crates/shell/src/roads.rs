//! Where a connection is after a unit, by the acts of its whole life (`woven::whole_of`; RFC 9000 §9.3; carryover mm-path-act): where its
//! client's newest 1-RTT packet with a frame that is no probing one came from; or no path the slot has to that address can be sent on
//! (no connection ID, or too small: `conn_paths::reaches`), and then `Act::Path` stands right after the packet and says where the
//! connection is (`road_told`). quictls says it of the packets a call processed (`quictls::followed::came_along`); those are the packets of the acts.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{addrs_apart, amp_told, amps_told, slot_amp};
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::{heard_ok, slot_told, stash_told};
#[cfg(verus_keep_ghost)]
use crate::credit::lemma_pkts_norm;
use crate::home_full::{goes_on, puts_all, steps_all};
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::pathed::*;
use crate::slot_paths::{slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, trs_lawful};
use quic::api_spec::conn_paths::*;
use quic::api_spec::conn_view::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::home_ids::home_ids;
#[cfg(verus_keep_ghost)]
use quic::api_spec::followed::{highest, rx_followed};
use quic::api_spec::ld_run::LdRun;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::followed::{lemma_followed_pump, lemma_followed_receive, rx_ends, came_along};
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::{lemma_feds_pump, lemma_feds_receive};

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// The slot has a path to `x`, and none that can be sent on: it has no connection ID of the client's, or carries no 1200 bytes. A client
/// whose connection ID is zero-length is short of none (RFC 9000 §9): for it only the second is left.
pub open spec fn shut(s: SpecSlot, x: Addr) -> bool {
    &&& exists|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == x
    &&& forall|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == x ==> !reaches(s.q.h3s.conn.paths.paths, p) && (
    s.q.h3s.conn.cids.peer_cids.zero_len_spec() ==> has_dcid(s.q.h3s.conn.paths.paths, p))
    // and the server took no ID from the handshake's path for one that has proved nothing (RFC 9000 §9.3.2)
    &&& home_ids(
        s.q.h3s.conn.paths.paths,
        s.q.h3s.conn.cids.peer_cids.entries(),
        s.q.h3s.conn.cids.peer_cids.received_cids(),
        s.q.h3s.conn.hs.hs_path,
    )
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// The first `m` acts end with a packet the connection has to follow; it did, or it could not and the next act says where it is.
pub open spec fn led_there(old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, m: int) -> bool {
    let x = ev_peer(new.hist[a[m - 1]->Opened_at]);
    ||| new.slots[c].addrs.contains_key(new.slots[c].q.h3s.conn.paths.paths.active_spec()) && road(new, c) == x
    ||| shut(new.slots[c], x) && m < a.len() && a[m] == (Act::Path { to: road(new, c) })
}

/// A unit that took slot `c`, its connection open after it, from `old` to `new`, and the acts of its life from `b` to `a`: each packet that the
/// unit put there and that moves a connection moved this one.
#[verifier::opaque]
pub open spec fn road_kept(old: SpecServer, new: SpecServer, c: ConnId, b: Seq<Act>, a: Seq<Act>) -> bool {
    old.slots.contains_key(c) && new.slots.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open ==> forall|m: int|
        b.len() < m <= a.len() && follows(#[trigger] a.take(m)) ==> led_there(old, new, c, a, m)
}

/// Unit `k`.
pub open spec fn road_told(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    road_kept(run[k], run[k + 1], c, whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j])
}

/// Every unit of the run.
#[verifier::opaque]
pub open spec fn roads_told(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId| 0 <= k < units.len() ==> #[trigger] road_told(run, units, k, c)
}

// =====================================================================================================================
// The packets of the acts
// =====================================================================================================================

/// The packets that `a` opened.
pub open spec fn plains(a: Seq<Act>) -> Seq<SpecPlain>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        match a.last() {
            Act::Opened { p, .. } => plains(a.drop_last()).push(p),
            _ => plains(a.drop_last()),
        }
    }
}

pub proof fn lemma_plains_strip(a: Seq<Act>)
    ensures
        plains(strip(a)) == plains(a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = strip(a.drop_last());
        lemma_plains_strip(a.drop_last());
        assert(b.push(blank(a.last())).drop_last() =~= b);
    }
}

proof fn lemma_plains_raw(h: Seq<Ev>, a: Seq<Act>)
    ensures
        got_pkts(raw(h, a)) == plains(a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_plains_raw(h, b);
        assert(raw(h, a) =~= raw(h, b).push(raw1(h, a.last())));
        lemma_got_push(raw(h, b), raw1(h, a.last()));
    }
}

/// The packets of the first `m` acts are the first packets; if act `m - 1` opened one, it is the last of those.
proof fn lemma_plains_take(a: Seq<Act>, m: int)
    requires
        0 <= m <= a.len(),
    ensures
        plains(a.take(m)).len() <= plains(a).len(),
        plains(a).take(plains(a.take(m)).len() as int) == plains(a.take(m)),
        m > 0 && a[m - 1] is Opened ==> plains(a.take(m)).len() == plains(a.take(m - 1)).len() + 1 && plains(a.take(m)).last() == a[m - 1]->Opened_p,
        plains(a.take(m)).len() == plains(a).len() ==> forall|i: int| m <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    decreases a.len(),
{
    if m > 0 {
        assert(a.take(m).drop_last() =~= a.take(m - 1));
    }
    if m == a.len() {
        assert(a.take(m) =~= a);
        assert(plains(a).take(plains(a).len() as int) =~= plains(a));
    } else {
        let b = a.drop_last();
        lemma_plains_take(b, m);
        assert(b.take(m) =~= a.take(m));
        assert(plains(a).take(plains(b).len() as int) =~= plains(b));
        assert(plains(a).take(plains(a.take(m)).len() as int) =~= plains(b).take(plains(a.take(m)).len() as int));
        if plains(a.take(m)).len() == plains(a).len() {
            assert forall|i: int| m <= i < a.len() implies !((#[trigger] a[i]) is Opened) by {
                if i < b.len() {
                    assert(b[i] == a[i]);
                }
            }
        }
    }
}

/// The largest number opened is no smaller than any.
proof fn lemma_plains_top(a: Seq<Act>, k: PacketKind)
    ensures
        forall|i: int| 0 <= i < plains(a).len() && (#[trigger] plains(a)[i]).kind == k ==> (largest_opened(a, k) matches Some(n) && plains(a)[i].pn <= n),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_plains_top(b, k);
        assert forall|i: int| 0 <= i < plains(a).len() && (#[trigger] plains(a)[i]).kind == k implies (largest_opened(a, k) matches Some(n) && plains(a)[i].pn
            <= n) by {
            if i < plains(b).len() {
                assert(plains(b)[i] == plains(a)[i]);
            }
        }
    }
}

/// The whole life's packets are those its connection processed.
pub proof fn lemma_plains_told(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        w.who.contains_key(c),
        world_ok(s, w),
        heard_ok(s, w),
        amps_told(h, s, w),
        wholes(w.ls, fs),
    ensures
        plains(fs[w.who[c]]) == rx_pkts(s.slots[c].q.h3s.conn),
{
    let j = w.who[c];
    let (l, q) = (w.ls[j], s.slots[c].q);
    assert(strip(fs[j]) == strip(l.acts)) by {
        reveal(wholes);
    }
    lemma_plains_strip(fs[j]);
    lemma_plains_strip(l.acts);
    lemma_plains_raw(s.hist, l.acts);
    assert(slot_told(s.hist, s.cfg, l, q)) by {
        reveal(heard_ok);
    }
    assert(got_pkts(raw(s.hist, l.acts)) == got_pkts(q.log)) by {
        reveal(told_by);
        lemma_pkts_norm(raw(s.hist, l.acts));
        lemma_pkts_norm(q.log);
    }
    assert(slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    reveal(amp_told);
}

// =====================================================================================================================
// The act
// =====================================================================================================================

/// The act that `pathed` puts in stands after the last packet, act `m - 1`, if the connection had to follow that and is elsewhere.
proof fn lemma_pathed_says(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr, m: int)
    requires
        0 <= n < m,
        m <= pathed(h, a, n, from, to).len(),
        follows(pathed(h, a, n, from, to).take(m)),
        forall|i: int| m <= i < pathed(h, a, n, from, to).len() ==> !((#[trigger] pathed(h, a, n, from, to)[i]) is Opened),
        ev_peer(h[pathed(h, a, n, from, to)[m - 1]->Opened_at]) != to,
    ensures
        m < pathed(h, a, n, from, to).len(),
        pathed(h, a, n, from, to)[m] == (Act::Path { to }),
{
    reveal(pathed);
    let g = pathed(h, a, n, from, to);
    let i = last_opened(a, n);
    lemma_last_opened(a, n);
    assert(g.take(m).last() == g[m - 1]);
    if g == a {
        lemma_last_is(a, n, m);
        lemma_went_last(h, a, n, from, m);
    } else {
        let b = turned(a, i, to);
        assert(b[i] == (Act::Path { to }));
        assert(b[i - 1] == a[i - 1]);
        if m < i {
            assert(!(g[i - 1] is Opened));
        } else if m > i {
            assert(m != i + 1);
            assert(b[m - 1] == a[m - 2]);
        }
    }
}

proof fn lemma_last_is(a: Seq<Act>, n: int, m: int)
    requires
        0 <= n < m <= a.len(),
        a[m - 1] is Opened,
        forall|i: int| m <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        last_opened(a, n) == m,
{
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i < m {
        assert(!(a[m - 1] is Opened));
    } else if i > m {
        assert(!(a[i - 1] is Opened));
    }
}

/// Nothing after the packet moves it.
proof fn lemma_went_last(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, m: int)
    requires
        0 <= n < m <= a.len(),
        follows(a.take(m)),
        forall|i: int| m <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        went(h, a, n, from) == ev_peer(h[a[m - 1]->Opened_at]),
    decreases a.len(),
{
    if m == a.len() {
        assert(a.take(m) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(m) =~= a.take(m));
        assert(a[a.len() - 1] == a.last());
        assert forall|i: int| m <= i < b.len() implies !((#[trigger] b[i]) is Opened) by {
            assert(b[i] == a[i]);
        }
        lemma_went_last(h, b, n, from, m);
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The unit's datagram, of `h[at]`, that slot `c` took on `path`.
pub open spec fn took_on(old: SpecServer, new: SpecServer, c: ConnId, at: int, path: PathId) -> bool {
    let (p, q) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    &&& came_along(p, q, path)
    &&& q.rx_log.len() > p.rx_log.len() ==> new.slots[c].addrs.contains_key(path) && new.slots[c].addrs[path] == ev_peer(new.hist[at])
}

/// Which one it is.
pub open spec fn unit_ix(old: SpecServer, u: Unit, w: World, c: ConnId) -> int {
    if u is Datagram {
        old.hist.len() as int
    } else {
        stash_ix(old.hist, w.owner, w.who[c], old.slots[c])
    }
}

/// A packet logged is on a path the slot has an address for.
proof fn lemma_ever_on(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId, a: SpecConn, path: Option<PathId>, n: nat)
    requires
        amps_told(h, s, w),
        w.who.contains_key(c),
        conn_fed(a, s.slots[c].q.h3s.conn, path, n),
        s.slots[c].q.h3s.conn.rx_log.len() > a.rx_log.len(),
    ensures
        path matches Some(p) && s.slots[c].addrs.contains_key(p),
{
    reveal(amps_told);
    assert(slot_amp(h, s, w, c));
    reveal(amp_told);
    reveal(conn_fed);
    reveal(quic::api_spec::path_by::path_held);
    let l = s.slots[c].q.h3s.conn.rx_log;
    let k = a.rx_log.len() as int;
    assert(path == Some(l[k].path));
    assert(s.slots[c].q.h3s.conn.paths.paths.ever(l[k].path));
}

/// A path table that keeps its invariant holds its active path.
proof fn lemma_active_held(c: SpecConn)
    requires
        trs_lawful(c),
    ensures
        c.paths.paths.has(c.paths.paths.active_spec()),
{
    reveal(trs_lawful);
    c.paths.paths.lemma_wf();
}

/// ... and the slot has its address.
pub(crate) proof fn lemma_slot_road(s: SpecServer, c: ConnId)
    requires
        slots_on_paths(s),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.paths.paths.has(s.slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        s.slots[c].addrs.contains_key(s.slots[c].q.h3s.conn.paths.paths.active_spec()),
{
    let k = s.slots[c].q.h3s.conn;
    assert(slot_on_paths(s.slots[c])) by {
        reveal(slots_on_paths);
    }
    lemma_conn_paths(k);
    assert(conn_paths(k).contains(k.paths.paths.active_spec()));
    assert(s.slots[c].addrs.dom().contains(k.paths.paths.active_spec()));
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_on(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> (path: PathId)
    requires
        unit_at(h, old, u, new, w, w2),
        amps_told(h, new, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        hears(old, u, new, c),
        old.slots[c].q.h3s.conn.rs is Some,
        heard_ok(old, w),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        took_on(old, new, c, unit_ix(old, u, w, c), path),
        // what was logged came on that path
        exists|len: nat| #[trigger] conn_fed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, Some(path), len),
        new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len() ==> 0 <= unit_ix(old, u, w, c) < new.hist.len(),
        // the active path is one the table holds, before and after
        old.slots[c].q.h3s.conn.paths.paths.has(old.slots[c].q.h3s.conn.paths.paths.active_spec()),
        new.slots[c].q.h3s.conn.paths.paths.has(new.slots[c].q.h3s.conn.paths.paths.active_spec()),
        old.slots[c].q.h3s.conn.paths.paths.wf(),
{
    hide(came_along);
    let (s, n) = (old.slots[c], new.slots[c]);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    reveal(hears);
    if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new));
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
        lemma_followed_receive(s.q, d, path, now, rnd, n.q, ev);
        assert(trs_lawful(s.q.h3s.conn) && trs_lawful(n.q.h3s.conn)) by {
            reveal(receive_step);
        }
        lemma_active_held(s.q.h3s.conn);
        lemma_active_held(n.q.h3s.conn);
        assert(s.q.h3s.conn.paths.paths.wf()) by {
            reveal(trs_lawful);
        }
        lemma_feds_receive(s.q, d, path, now, rnd, n.q, ev);
        if n.q.h3s.conn.rx_log.len() > s.q.h3s.conn.rx_log.len() {
            lemma_ever_on(h, new, w2, c, s.q.h3s.conn, Some(path), d.len());
        }
        assert(conn_fed(s.q.h3s.conn, n.q.h3s.conn, Some(path), d.len()));
        path
    } else {
        crate::home_unit::lemma_pumped_is(old, u, new);
        let (now, rnd) = (u->Pump_now, u->Pump_rnd);
        let (e, ev, prog) = pumped(old, u, new);
        let path = match stash_path(s.q) {
            Some(p) => p,
            None => 0,
        };
        lemma_followed_pump(s.q, now, rnd, n.q, ev, prog, path);
        assert(quictls::api_spec::qs_view::stash_on_path(s.q)) by {
            reveal(unit_at);
            reveal(crate::slot_paths::slots_on_paths);
        }
        assert(trs_lawful(s.q.h3s.conn) && trs_lawful(n.q.h3s.conn)) by {
            reveal(pump_step);
        }
        lemma_active_held(s.q.h3s.conn);
        lemma_active_held(n.q.h3s.conn);
        assert(s.q.h3s.conn.paths.paths.wf()) by {
            reveal(trs_lawful);
        }
        lemma_feds_pump(s.q, now, rnd, n.q, ev, prog);
        if n.q.h3s.conn.rx_log.len() > s.q.h3s.conn.rx_log.len() {
            lemma_ever_on(h, new, w2, c, s.q.h3s.conn, stash_path(s.q), 0);
            assert(stash_told(old.hist, w.owner, w.who[c], s)) by {
                reveal(heard_ok);
            }
            lemma_stash_ix(old.hist, w.owner, w.who[c], s);
            assert(new.hist == old.hist);
        }
        if stash_path(s.q) is None {
            quic::api_spec::conn_fed::lemma_fed_any(s.q.h3s.conn, n.q.h3s.conn, Some(path));
        }
        assert(conn_fed(s.q.h3s.conn, n.q.h3s.conn, Some(path), 0));
        path
    }
}

/// No entry of a log is a datagram sent.
proof fn lemma_log_unsent(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|t: int| 0 <= t < log_acts(log, n, k, at, r, m).len() ==> !((#[trigger] log_acts(log, n, k, at, r, m)[t]) is Sent),
    decreases k,
{
    reveal_with_fuel(log_acts, 1);
    if !(k <= n || k <= 0) {
        lemma_log_unsent(log, n, k - 1, at, r, m);
    }
}

/// What `lemma_new_opened` says of an act the unit puts.
pub open spec fn new_put(on: bool, ix: int) -> spec_fn(Act) -> bool {
    |y: Act| (y is Opened ==> on && y->Opened_at == ix) && (on ==> !(y is Sent || y is Tick))
}

/// Every act the unit puts beside recovery's is one (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_new_puts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        world_ok(old, w),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        puts_all(w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int), new_put(hears(old, u, new, c), unit_ix(old, u, w, c))),
{
    let j = w.who[c];
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let on = hears(old, u, new, c);
    let ix = unit_ix(old, u, w, c);
    let q = new_put(on, ix);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            if on {
                let ss = crate::home_unit::lemma_more_heard(old, u, new, w, w2, c);
                assert(!(u is Transmit) && !(u is Observe)) by {
                    reveal(hears);
                }
                crate::idled::lemma_unit_unmoved(h, old, u, new, w, w2, c);
                assert(!(xs[i] is Tick));
                let ys = heard_more(w.ls[j], old.slots[c].q.log, new.slots[c].q.log, ix, draw_ix(old.hist));
                lemma_log_at(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, ix, draw_ix(old.hist), w.ls[j].acts.len());
                assert(xs == ys + ss);
                lemma_log_unsent(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, ix, draw_ix(old.hist), w.ls[j].acts.len());
                if i < ys.len() {
                    assert(xs[i] == ys[i]);
                } else {
                    assert(xs[i] == ss[i - ys.len()]);
                }
            } else {
                crate::home_unit::lemma_more_quiet(old, u, new, w, w2, c);
            }
        }
    }
}

/// ... and every act of recovery's steps (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_new_steps(r: LdRun, m: Map<PathId, Addr>, o: int, on: bool, ix: int)
    requires
        0 <= o <= r.steps.len(),
    ensures
        steps_all(r, m, o, new_put(on, ix)),
{
    let q = new_put(on, ix);
    assert(steps_all(r, m, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m);
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, m);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(is_rec(ys[i]));
        }
    }
}

/// Every packet the unit put into the life is of its datagram, and a unit that heard put no datagram sent there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_new_opened(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, h: Seq<Ev>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w.who[c];
            let a = whole_next(old, u, new, w, w2, fs)[j];
            &&& fs[j].len() <= a.len() && a.take(fs[j].len() as int) == fs[j]
            &&& forall|i: int| fs[j].len() <= i < a.len() && (#[trigger] a[i]) is Opened ==> hears(old, u, new, c) && a[i]->Opened_at == unit_ix(old, u, w, c)
            &&& hears(old, u, new, c) ==> forall|i: int| fs[j].len() <= i < a.len() ==> !((#[trigger] a[i]) is Sent || a[i] is Tick)
        }),
{
    let j = w.who[c];
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(unit_ok(old, u, new) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    let (b, r, m) = (fs[j], new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let q = new_put(hears(old, u, new, c), unit_ix(old, u, w, c));
    assert(0 <= o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    lemma_new_puts(h, old, u, new, w, w2, c);
    lemma_new_steps(r, m, o, hears(old, u, new, c), unit_ix(old, u, w, c));
    crate::home_full::lemma_on_woven(r, m, u is Transmit, o, b, xs, q);
    let a = woven(r, m, u is Transmit, o, b, xs);
    assert(b.len() <= a.len() && a.take(b.len() as int) == b && forall|i: int| b.len() <= i < a.len() ==> q(#[trigger] a[i])) by {
        reveal(goes_on);
    }
    if on_road(old, new, c) {
        lemma_pathed_all(new.hist, a, b.len() as int, road(old, c), road(new, c), q);
    }
}

/// What holds of the acts from the `n`th on, and of the act put in, holds of all from there.
pub proof fn lemma_pathed_all(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr, q: spec_fn(Act) -> bool)
    requires
        0 <= n <= a.len(),
        forall|i: int| n <= i < a.len() ==> q(#[trigger] a[i]),
        q(Act::Path { to }),
    ensures
        n <= pathed(h, a, n, from, to).len(),
        pathed(h, a, n, from, to).take(n) == a.take(n),
        forall|i: int| n <= i < pathed(h, a, n, from, to).len() ==> q(#[trigger] pathed(h, a, n, from, to)[i]),
{
    reveal(pathed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        let b = turned(a, i, to);
        assert(b.take(n) =~= a.take(n));
        assert forall|m: int| n <= m < b.len() implies q(#[trigger] b[m]) by {
            if m < i {
                assert(b[m] == a[m]);
            } else if m > i {
                assert(b[m] == a[m - 1]);
            }
        }
    }
}

proof fn lemma_log_at(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= k <= log.len(),
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> ((#[trigger] log_acts(log, n, k, at, r, m)[i]) is Opened ==> log_acts(log, n, k, at, r, m)[i]->Opened_at
            == at),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_at(log, n, k - 1, at, r, m);
    }
}

/// The packets processed and the acts, met: act `m - 1` is the unit's last packet, and the connection went where it came from.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_there(p: SpecConn, s: SpecSlot, path: PathId, a: Seq<Act>, n: int, m: int, x: Addr)
    requires
        s.q.h3s.conn.v_phase_spec() is Open,
        came_along(p, s.q.h3s.conn, path),
        plains(a.take(n)) == rx_pkts(p),
        plains(a) == rx_pkts(s.q.h3s.conn),
        0 <= n < m <= a.len(),
        follows(a.take(m)),
        addrs_apart(s.addrs),
        s.q.h3s.conn.rx_log.len() > p.rx_log.len() ==> s.addrs.contains_key(path) && s.addrs[path] == x,
    ensures
        s.q.h3s.conn.paths.paths.active_spec() == path && s.addrs.contains_key(path) && s.addrs[path] == x || shut(s, x),
        forall|i: int| m <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
        s.q.h3s.conn.rx_log.len() > p.rx_log.len(),
        path_followed(s.q.h3s.conn.paths.paths, path, a[m - 1]->Opened_p.frames, s.q.h3s.conn.cids.peer_cids, s.q.h3s.conn.hs.hs_path),
        !frames_probe(a[m - 1]->Opened_p.frames),
{
    let q = s.q.h3s.conn;
    let b = a.take(m);
    assert(b.last() == a[m - 1]);
    lemma_plains_take(a, m);
    lemma_plains_take(a.take(m - 1), n);
    assert(a.take(m - 1).take(n) =~= a.take(n));
    let v = plains(b).len() - 1;
    assert(plains(a)[v] == plains(b)[v]) by {
        assert(plains(a).take(plains(b).len() as int)[v] == plains(a)[v]);
    }
    assert(plains(b)[v] == plains(b).last());
    assert(rx_pkts(q)[v] == q.rx_log[v].p);
    assert(rx_pkts(q).len() == q.rx_log.len() && rx_pkts(p).len() == p.rx_log.len());
    assert(p.rx_log.len() <= v < q.rx_log.len());
    assert(v == q.rx_log.len() - 1) by {
        reveal(rx_ends);
    }
    let pn = a[m - 1]->Opened_p.pn;
    assert(highest(q.rx_log, pn)) by {
        lemma_plains_top(b, PacketKind::OneRtt);
        assert(plains(b) =~= plains(a));
        assert forall|i: int| 0 <= i < q.rx_log.len() && (#[trigger] q.rx_log[i]).p.kind is OneRtt implies q.rx_log[i].p.pn <= pn by {
            assert(rx_pkts(q)[i] == q.rx_log[i].p);
            assert(plains(b)[i].kind == PacketKind::OneRtt);
        }
    }
    assert(path_followed(q.paths.paths, path, a[m - 1]->Opened_p.frames, q.cids.peer_cids, q.hs.hs_path)) by {
        reveal(rx_followed);
    }
    assert(probing(a[m - 1]->Opened_p.frames) == frames_probe(a[m - 1]->Opened_p.frames));
    assert(!probing(a[m - 1]->Opened_p.frames));
}

/// One unit, of a slot that it left open.
#[verifier::spinoff_prover]
proof fn lemma_road_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, m: int)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        amps_told(h, old, w) && amps_told(h, new, w2),
        heard_ok(old, w) && heard_ok(new, w2),
        slots_on_paths(old) && slots_on_paths(new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        wholes(w.ls, fs),
        wholes(w2.ls, whole_next(old, u, new, w, w2, fs)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        fs[w.who[c]].len() < m <= whole_next(old, u, new, w, w2, fs)[w.who[c]].len(),
        follows(whole_next(old, u, new, w, w2, fs)[w.who[c]].take(m)),
    ensures
        led_there(old, new, c, whole_next(old, u, new, w, w2, fs)[w.who[c]], m),
{
    hide(came_along);
    let j = w.who[c];
    let gs = whole_next(old, u, new, w, w2, fs);
    let (b, a) = (fs[j], gs[j]);
    let n = b.len() as int;
    let (p, s) = (old.slots[c].q.h3s.conn, new.slots[c]);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_new_opened(old, u, new, w, w2, fs, h, c);
    assert(world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    lemma_plains_told(h, cfg, old, w, fs, c);
    lemma_plains_told(h, cfg, new, w2, gs, c);
    assert(a.take(m).last() == a[m - 1]);
    assert(p.rs is Some && addrs_apart(s.addrs)) by {
        reveal(amps_told);
        assert(slot_amp(h, old, w, c) && slot_amp(h, new, w2, c));
        reveal(amp_told);
    }
    let path = lemma_took_on(h, old, u, new, w, w2, c);
    lemma_slot_road(old, c);
    lemma_slot_road(new, c);
    assert(on_road(old, new, c));
    let x = ev_peer(new.hist[unit_ix(old, u, w, c)]);
    lemma_there(p, s, path, a, n, m, x);
    if road(new, c) != x {
        crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
        let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
        let y = woven(s.q.h3s.conn.ld, s.addrs, u is Transmit, p.ld.steps.len() as int, b, xs);
        let g = pathed(new.hist, y, n, road(old, c), road(new, c));
        // The path act of a timer stands last, and no clock is read there (`follows`): `m` is short of it.
        assert(a.take(m).last() is Opened);
        assert(a.take(m) =~= g.take(m));
        assert forall|i: int| m <= i < g.len() implies !((#[trigger] g[i]) is Opened) by {
            assert(a[i] == g[i]);
        }
        lemma_pathed_says(new.hist, y, n, road(old, c), road(new, c), m);
        assert(a[m] == g[m]);
    }
}

/// What it goes by.
#[verifier::opaque]
pub(crate) open spec fn road_facts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> bool {
    &&& unit_at(h, old, u, new, w, w2)
    &&& acts_as(w2, acts_next(old, u, new, w))
    &&& amps_told(h, old, w) && amps_told(h, new, w2)
    &&& heard_ok(old, w) && heard_ok(new, w2)
    &&& slots_on_paths(old) && slots_on_paths(new)
    &&& wholes(w.ls, fs)
    &&& wholes(w2.ls, whole_next(old, u, new, w, w2, fs))
}

/// ... of all its packets.
#[verifier::spinoff_prover]
proof fn lemma_road_all(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        road_kept(old, new, c, fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]),
{
    hide(led_there);
    hide(follows);
    reveal(road_kept);
    reveal(road_facts);
    lemma_both_lead(h, old, u, new, w, w2, c);
    let a = whole_next(old, u, new, w, w2, fs)[w.who[c]];
    if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        assert forall|m: int| fs[w.who[c]].len() < m <= a.len() && follows(#[trigger] a.take(m)) implies led_there(old, new, c, a, m) by {
            lemma_road_unit(h, cfg, old, u, new, w, w2, fs, c, m);
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// What unit `k` goes by: the lives and their connections at both of its views.
pub(crate) proof fn lemma_road_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        whole_of(run, units, k + 1) == whole_next(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, whole_of(run, units, k)),
        road_facts(h, run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, whole_of(run, units, k)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    reveal(road_facts);
    lemma_next_of(run, units, k);
    lemma_unit_at(h, cfg, run, units, k);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k + 1);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
    lemma_paths_at(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_wholes_upto(h, cfg, run, units, k + 1, k + 1);
}

/// The slots of both of unit `k`'s views hold their connections' paths.
proof fn lemma_paths_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        slots_on_paths(run[k]) && slots_on_paths(run[k + 1]),
{
    assert(run.len() == units.len() + 1);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k + 1);
}

/// One more unit, of the lives and of the whole ones.
pub(crate) proof fn lemma_next_of(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        0 <= k < units.len(),
    ensures
        acts_as(led_of(run, units, k + 1).0, acts_next(run[k], units[k], run[k + 1], led_of(run, units, k).0)),
        whole_of(run, units, k + 1) == whole_next(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, whole_of(run, units, k)),
{
    reveal(led_next);
}

/// A slot that is not there before and after.
proof fn lemma_road_none(old: SpecServer, new: SpecServer, c: ConnId, b: Seq<Act>, a: Seq<Act>)
    requires
        !(old.slots.contains_key(c) && new.slots.contains_key(c)),
    ensures
        road_kept(old, new, c, b, a),
{
    reveal(road_kept);
}

/// A slot that is there leads a life.
proof fn lemma_both_lead(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        w.who.contains_key(c) && w2.who.contains_key(c),
{
    reveal(unit_at);
    assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
}

/// Unit `k` and slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_road_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        road_told(run, units, k, c),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    if old.slots.contains_key(c) && new.slots.contains_key(c) {
        lemma_road_facts(h, cfg, run, units, k);
        lemma_road_all(h, cfg, old, u, new, w, w2, whole_of(run, units, k), c);
    } else {
        lemma_road_none(old, new, c, whole_of(run, units, k)[w.who[c]], whole_of(run, units, k + 1)[w.who[c]]);
    }
}

/// Slot `c`'s connection is open. Opaque: the open term in the `requires` of a lemma over a whole run sends Z3 into a matching loop.
#[verifier::opaque]
pub open spec fn open_slot(s: SpecServer, c: ConnId) -> bool {
    s.slots[c].q.h3s.conn.v_phase_spec() is Open
}

/// An act opened after the packets that `a` had is one of the packets after them.
pub proof fn lemma_plain_new(a: Seq<Act>, b: Seq<Act>, i: int) -> (x: int)
    requires
        a.len() <= i < b.len(),
        b.take(a.len() as int) == a,
        b[i] is Opened,
    ensures
        plains(a).len() <= x < plains(b).len(),
        plains(b)[x] == b[i]->Opened_p,
    decreases b.len(),
{
    let d = b.drop_last();
    if i == b.len() - 1 {
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        lemma_plains_grew(a, d);
        plains(d).len() as int
    } else {
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        assert(d[i] == b[i]);
        let x = lemma_plain_new(a, d, i);
        assert(plains(b)[x] == plains(d)[x]);
        x
    }
}

proof fn lemma_plains_grew(a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
    ensures
        plains(a).len() <= plains(b).len(),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        lemma_plains_grew(a, b.drop_last());
    }
}

/// Each packet that the acts of `a` to `b` opened is one that `p` to `q` logged since, on `path`, whose address in `m` it came from.
pub open spec fn opened_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, p: SpecConn, q: SpecConn, m: Map<PathId, Addr>, path: PathId) -> bool {
    forall|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened ==> {
        &&& m.contains_key(path)
        &&& ev_peer(h[b[i]->Opened_at]) == m[path]
        &&& exists|x: int| p.rx_log.len() <= x < q.rx_log.len() && (#[trigger] q.rx_log[x]).p == b[i]->Opened_p && q.rx_log[x].path == path
    }
}

/// Acts `b` past `a` that opened a packet sent no datagram, and the connection `p` they started from had its table.
#[verifier::opaque]
pub open spec fn heard_alone(a: Seq<Act>, b: Seq<Act>, p: SpecConn) -> bool {
    (exists|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened) ==> p.paths.paths.wf() && forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Sent)
}

/// ... of one unit, by what it goes by.
#[verifier::spinoff_prover]
proof fn lemma_new_at(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId) -> (path: PathId)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        open_slot(new, c),
    ensures
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        fs[w.who[c]].len() <= whole_next(old, u, new, w, w2, fs)[w.who[c]].len(),
        whole_next(old, u, new, w, w2, fs)[w.who[c]].take(fs[w.who[c]].len() as int) == fs[w.who[c]],
        opened_on(h, fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]], old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn,
            new.slots[c].addrs, path),
        heard_alone(fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]], old.slots[c].q.h3s.conn),
{
    hide(came_along);
    reveal(heard_alone);
    reveal(road_facts);
    lemma_both_lead(h, old, u, new, w, w2, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    let gs = whole_next(old, u, new, w, w2, fs);
    let j = w.who[c];
    let (a, b) = (fs[j], gs[j]);
    assert(new.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        reveal(open_slot);
    }
    lemma_new_opened(old, u, new, w, w2, fs, h, c);
    assert(world_ok(old, w) && world_ok(new, w2) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_plains_told(h, cfg, old, w, fs, c);
    lemma_plains_told(h, cfg, new, w2, gs, c);
    let (p, q) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let m2 = new.slots[c].addrs;
    assert(p.rs is Some) by {
        reveal(amps_told);
        assert(slot_amp(h, old, w, c));
        reveal(amp_told);
    }
    if exists|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened {
        let i0 = choose|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened;
        assert(hears(old, u, new, c));
        let path = lemma_took_on(h, old, u, new, w, w2, c);
        let len = choose|len: nat| #[trigger] conn_fed(p, q, Some(path), len);
        reveal(quic::api_spec::conn_fed::conn_fed);
        assert forall|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened implies {
            &&& m2.contains_key(path)
            &&& ev_peer(h[b[i]->Opened_at]) == m2[path]
            &&& exists|x: int| p.rx_log.len() <= x < q.rx_log.len() && (#[trigger] q.rx_log[x]).p == b[i]->Opened_p && q.rx_log[x].path == path
        } by {
            let x = lemma_plain_new(a, b, i);
            assert(rx_pkts(q)[x] == q.rx_log[x].p);
            assert(q.rx_log[x].path == path) by {
                assert(Some(path) == Some(q.rx_log[x].path));
            }
            assert(new.hist[unit_ix(old, u, w, c)] == h[unit_ix(old, u, w, c)]);
        }
        path
    } else {
        0
    }
}

/// Over unit `k`, of an open slot that was there: the acts of its life go on, and each packet they opened since is one the
/// connection logged since, on one path, whose address it came from.
#[verifier::spinoff_prover]
pub proof fn lemma_new_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> (path: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        open_slot(run[k + 1], c),
    ensures
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k + 1).0.who.contains_key(c)
            && led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        whole_of(run, units, k)[led_of(run, units, k).0.who[c]].len() <= whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]].len(),
        whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]].take(whole_of(run, units, k)[led_of(run, units, k).0.who[c]].len() as int)
            == whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
        opened_on(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]],
            run[k].slots[c].q.h3s.conn, run[k + 1].slots[c].q.h3s.conn, run[k + 1].slots[c].addrs, path),
        heard_alone(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]],
            run[k].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    hide(opened_on);
    lemma_road_facts(h, cfg, run, units, k);
    lemma_new_at(h, cfg, run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, whole_of(run, units, k), c)
}

/// The connections of a run follow their clients.
pub proof fn lemma_roads_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
    ensures
        roads_told(run, units),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(road_told);
    reveal(roads_told);
    assert forall|k: int, c: ConnId| 0 <= k < units.len() implies #[trigger] road_told(run, units, k, c) by {
        lemma_road_at(h, cfg, run, units, k, c);
    }
}

// =====================================================================================================================
// The act, where it stands
// =====================================================================================================================

/// Each `Act::Path` of `a` stands right after a packet opened; and after one that moves a connection (`follows`) it says
/// another address than the packet's, which is where the packets alone would have the connection.
#[verifier::opaque]
pub open spec fn off_road(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() && a[i] is Path && #[trigger] follows(a.take(i)) ==> 0 < i && a[i - 1] is Opened && a[i]->Path_to != ev_peer(h[a[i - 1]->Opened_at])
}

/// Acts that add no `Act::Path`.
proof fn lemma_off_goes_on(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>)
    requires
        off_road(h, b),
        goes_on(b, a, |y: Act| !(y is Path)),
    ensures
        off_road(h, a),
{
    hide(follows);
    reveal(off_road);
    reveal(goes_on);
    assert forall|i: int| 0 <= i < a.len() && a[i] is Path && #[trigger] follows(a.take(i)) implies 0 < i && a[i - 1] is Opened && a[i]->Path_to != ev_peer(h[a[i - 1]->Opened_at]) by {
        if i >= b.len() {
            assert(!(a[i] is Path));
        }
        assert(a[i] == a.take(b.len() as int)[i]);
        assert(a.take(i) =~= b.take(i));
        assert(follows(b.take(i)));
        assert(0 < i && b[i - 1] is Opened);
        assert(a[i - 1] == a.take(b.len() as int)[i - 1]);
    }
}

/// The act that `turned` puts after the `p`th, the last packet that was opened.
proof fn lemma_off_turned(h: Seq<Ev>, a: Seq<Act>, p: int, to: Addr)
    requires
        off_road(h, a),
        0 < p <= a.len(),
        a[p - 1] is Opened,
        forall|i: int| p <= i < a.len() ==> !((#[trigger] a[i]) is Path),
        follows(a.take(p)) ==> to != ev_peer(h[a[p - 1]->Opened_at]),
    ensures
        off_road(h, turned(a, p, to)),
{
    hide(follows);
    reveal(off_road);
    let out = turned(a, p, to);
    assert forall|i: int| 0 <= i < out.len() && out[i] is Path && #[trigger] follows(out.take(i)) implies 0 < i && out[i - 1] is Opened && out[i]->Path_to != ev_peer(h[out[i - 1]->Opened_at]) by {
        if i < p {
            assert(out[i] == a[i]);
            assert(out.take(i) =~= a.take(i));
            assert(follows(a.take(i)));
            assert(0 < i && a[i - 1] is Opened);
            assert(out[i - 1] == a[i - 1]);
        } else if i == p {
            assert(out[i] == (Act::Path { to }) && out[i - 1] == a[p - 1]);
            assert(out.take(i) =~= a.take(p));
        } else {
            assert(out[i] == a[i - 1]);
            assert(!(a[i - 1] is Path));
        }
    }
}

/// The act that `woven::strayed` adds at the end, which names another address than that of a packet followed just before.
proof fn lemma_off_pushed(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        off_road(h, a),
        follows(a) ==> to != ev_peer(h[a.last()->Opened_at]),
    ensures
        off_road(h, a.push(Act::Path { to })),
{
    hide(follows);
    reveal(off_road);
    let out = a.push(Act::Path { to });
    assert forall|i: int| 0 <= i < out.len() && out[i] is Path && #[trigger] follows(out.take(i)) implies 0 < i && out[i - 1] is Opened && out[i]->Path_to != ev_peer(h[out[i - 1]->Opened_at]) by {
        if i < a.len() {
            assert(out[i] == a[i]);
            assert(out.take(i) =~= a.take(i));
            if 0 < i {
                assert(out[i - 1] == a[i - 1]);
            } else {
                reveal(follows);
            }
        } else {
            assert(out.take(i) =~= a);
            reveal(follows);
        }
    }
}

/// Loss recovery's acts and the unit's own say no path.
proof fn lemma_woven_no_path(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
    ensures
        goes_on(b, woven(r, m, tx, o, b, xs), |y: Act| !(y is Path)),
{
    let q = |y: Act| !(y is Path);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
    }
    assert(steps_all(r, m, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, m);
        }
    }
    crate::home_full::lemma_on_woven(r, m, tx, o, b, xs, q);
}

/// Where the unit's packet is in the history.
proof fn lemma_unit_within(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w),
        w.who.contains_key(c),
        old.slots.contains_key(c),
    ensures
        0 <= unit_ix(old, u, w, c) < new.hist.len(),
        h[unit_ix(old, u, w, c)] == new.hist[unit_ix(old, u, w, c)],
{
    assert(unit_ok(old, u, new) && old.hist.len() > 0 && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(new.hist)) by {
        reveal(unit_at);
    }
    if !(u is Datagram) {
        assert(stash_told(old.hist, w.owner, w.who[c], old.slots[c])) by {
            reveal(heard_ok);
        }
        crate::exact::lemma_stash_ix(old.hist, w.owner, w.who[c], old.slots[c]);
    }
    let at = unit_ix(old, u, w, c);
    assert(h.take(new.hist.len() as int)[at] == h[at]);
}

/// The acts of the unit, woven, of a slot that is open after it: they add no `Act::Path`.
#[verifier::spinoff_prover]
proof fn lemma_off_woven(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, b: Seq<Act>, xs: Seq<Act>)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        off_road(h, b),
    ensures
        off_road(h, woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, if old.slots.contains_key(c) {
            old.slots[c].q.h3s.conn.ld.steps.len() as int
        } else {
            0
        }, b, xs)),
{
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    assert(0 <= o <= r.steps.len()) by {
        if old.slots.contains_key(c) {
            assert(w.who.contains_key(c)) by {
                reveal(unit_at);
                assert(old.slots.dom().contains(c));
            }
            lemma_unit_before(h, old, u, new, w, w2, c);
            reveal(LdRun::grew);
        }
    }
    lemma_woven_no_path(r, m, u is Transmit, o, b, xs);
    lemma_off_goes_on(h, b, woven(r, m, u is Transmit, o, b, xs));
}

/// The life of an open slot that has an address before the unit and after it, with the act that the unit's end may add.
#[verifier::spinoff_prover]
proof fn lemma_off_open(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        on_road(old, new, c),
        off_road(h, fs[w.who[c]]),
    ensures
        off_road(h, whole_next(old, u, new, w, w2, fs)[w.who[c]]),
{
    hide(follows);
    reveal(road_facts);
    lemma_both_lead(h, old, u, new, w, w2, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_new_opened(old, u, new, w, w2, fs, h, c);
    let j = w.who[c];
    let (b, r, m) = (fs[j], new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let a = woven(r, m, u is Transmit, o, b, xs);
    lemma_off_woven(h, old, u, new, w, w2, c, b, xs);
    let n = b.len() as int;
    let (from, to) = (road(old, c), road(new, c));
    let out = whole_next(old, u, new, w, w2, fs)[j];
    let gp = pathed(new.hist, a, n, from, to);
    assert(out == strayed(old, u, new, c, gp)) by {
        reveal(whole_next);
    }
    assert(off_road(h, gp)) by {
    if gp != a {
        reveal(pathed);
        lemma_last_opened(a, n);
        let p = last_opened(a, n);
        assert(p > 0 && went(new.hist, a, n, from) != to);
        assert(gp == turned(a, p, to));
        assert(gp[p - 1] == a[p - 1]);
        assert(out[p - 1] == gp[p - 1]);
        assert(a[p - 1]->Opened_at == unit_ix(old, u, w, c));
        lemma_unit_within(h, old, u, new, w, w2, c);
        if follows(a.take(p)) {
            lemma_went_last(new.hist, a, n, from, p);
        }
        assert(goes_on(b, a, |y: Act| !(y is Path))) by {
            assert(0 <= o <= r.steps.len()) by {
                lemma_unit_before(h, old, u, new, w, w2, c);
                reveal(LdRun::grew);
            }
            lemma_woven_no_path(r, m, u is Transmit, o, b, xs);
        }
        assert forall|i: int| p <= i < a.len() implies !((#[trigger] a[i]) is Path) by {
            reveal(goes_on);
        }
        lemma_off_turned(h, a, p, to);
    }
    }
    if out != gp {
        assert(out == gp.push(Act::Path { to }));
        if follows(gp) {
            reveal(follows);
            let at = gp.last()->Opened_at;
            assert(world_ok(new, w2)) by {
                reveal(unit_at);
            }
            assert(0 <= j < w2.ls.len() && strip(out) == strip(w2.ls[j].acts)) by {
                assert(w2.who.contains_key(c) && w2.who[c] == j);
                reveal(wholes);
                assert(wholes(w2.ls, whole_next(old, u, new, w, w2, fs)));
                assert(strip(whole_next(old, u, new, w, w2, fs)[j]) == strip(w2.ls[j].acts));
            }
            crate::recs::lemma_owned_in(new, w2, j);
            assert(out[gp.len() - 1] == gp.last());
            crate::gone_held::lemma_opened_in(new.hist, w2.ls[j].acts, out, gp.len() - 1);
            assert(new.hist.is_prefix_of(h)) by {
                reveal(unit_at);
            }
            assert(h.take(new.hist.len() as int)[at] == h[at]);
            assert(to != ev_peer(h[at]));
        }
        lemma_off_pushed(h, gp, to);
    }
}

/// One unit keeps it, of every life.
#[verifier::spinoff_prover]
proof fn lemma_off_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        world_ok(new, w2),
        fs.len() == w.ls.len(),
        forall|i: int| 0 <= i < fs.len() ==> off_road(h, #[trigger] fs[i]),
        0 <= j < w2.ls.len(),
    ensures
        off_road(h, whole_next(old, u, new, w, w2, fs)[j]),
{
    let (b, n) = if j < w.ls.len() {
        (fs[j], w.ls[j].acts.len() as int)
    } else {
        (Seq::empty(), 0)
    };
    assert(off_road(h, b)) by {
        reveal(off_road);
    }
    let xs = w2.ls[j].acts.skip(n);
    let c = crate::wrote::leader(w2, j);
    if led(w2, j) && new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(new.slots.contains_key(c)) by {
            reveal(world_ok);
        }
        assert(unit_at(h, old, u, new, w, w2)) by {
            reveal(road_facts);
        }
        if on_road(old, new, c) {
            assert(w.who.contains_key(c)) by {
                reveal(unit_at);
                assert(old.slots.dom().contains(c));
            }
            crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
            lemma_off_open(h, old, u, new, w, w2, fs, c);
        } else {
            lemma_off_led(h, old, u, new, w, w2, fs, j);
        }
    } else {
        assert(unit_at(h, old, u, new, w, w2)) by {
            reveal(road_facts);
        }
        lemma_off_said(h, old, u, new, w, w2, fs, j);
    }
}

/// ... of an open slot with no address at one of the unit's ends.
#[verifier::spinoff_prover]
proof fn lemma_off_led(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        0 <= j < w2.ls.len(),
        led(w2, j),
        w2.who.contains_key(crate::wrote::leader(w2, j)) && w2.who[crate::wrote::leader(w2, j)] == j,
        new.slots[crate::wrote::leader(w2, j)].q.h3s.conn.v_phase_spec() is Open,
        !on_road(old, new, crate::wrote::leader(w2, j)),
        off_road(h, if j < w.ls.len() { fs[j] } else { Seq::empty() }),
    ensures
        off_road(h, whole_next(old, u, new, w, w2, fs)[j]),
{
    let (b, n) = if j < w.ls.len() {
        (fs[j], w.ls[j].acts.len() as int)
    } else {
        (Seq::empty(), 0)
    };
    let c = crate::wrote::leader(w2, j);
    let xs = w2.ls[j].acts.skip(n);
    assert(unit_at(h, old, u, new, w, w2)) by {
        reveal(road_facts);
    }
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let r = new.slots[c].q.h3s.conn.ld;
    assert(whole_next(old, u, new, w, w2, fs)[j] == woven(r, new.slots[c].addrs, u is Transmit, o, b, xs)) by {
        reveal(whole_next);
    }
    lemma_off_woven(h, old, u, new, w, w2, c, b, xs);
}

/// ... of a life whose slot is not open: only the unit's own acts are put on.
#[verifier::spinoff_prover]
proof fn lemma_off_said(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        0 <= j < w2.ls.len(),
        !(led(w2, j) && new.slots[crate::wrote::leader(w2, j)].q.h3s.conn.v_phase_spec() is Open),
        off_road(h, if j < w.ls.len() { fs[j] } else { Seq::empty() }),
        unit_at(h, old, u, new, w, w2),
    ensures
        off_road(h, whole_next(old, u, new, w, w2, fs)[j]),
{
    let (b, n) = if j < w.ls.len() {
        (fs[j], w.ls[j].acts.len() as int)
    } else {
        (Seq::empty(), 0)
    };
    let xs = w2.ls[j].acts.skip(n);
    let c = crate::wrote::leader(w2, j);
    if led(w2, j) && u is Transmit && u->Transmit_slot == c && ending_unit(old, new, c) {
        // The transmit that ended it: recovery's steps are woven in as far as it was open (`woven::whole_one`).
        assert(ends_here(old, u, new, w2, j));
        lemma_ends_shape(h, old, u, new, w, w2, fs, j);
        let r = end_ld(old, u->Transmit_now, new, c);
        let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
        lemma_woven_no_path(r, new.slots[c].addrs, true, o, b, xs);
        lemma_off_goes_on(h, b, woven(r, new.slots[c].addrs, true, o, b, xs));
    } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
        // The datagram that ended it: the history before the ending packet is woven in (`woven::whole_one`).
        crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
        let z = cut_ld(old, u->Datagram_now, new, c);
        let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
        lemma_woven_no_path(z, new.slots[c].addrs, false, o, b, xs);
        lemma_off_goes_on(h, b, woven(z, new.slots[c].addrs, false, o, b, xs));
    } else {
        let q = |y: Act| !(y is Path);
        assert(whole_next(old, u, new, w, w2, fs)[j] == put_all(b, xs)) by {
            reveal(whole_next);
        }
        assert(puts_all(xs, q)) by {
            reveal(puts_all);
        }
        crate::home_full::lemma_on_put_all(b, xs, q);
        lemma_off_goes_on(h, b, put_all(b, xs));
    }
}

/// Every whole life of a run.
pub proof fn lemma_off_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|j: int| 0 <= j < whole_of(run, units, k).len() ==> off_road(h, #[trigger] whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_off_upto(h, cfg, run, units, i);
        assert(all_off(h, whole_of(run, units, i))) by {
            reveal(all_off);
        }
        lemma_off_step(h, cfg, run, units, i);
        reveal(all_off);
        assert(i + 1 == k);
    } else {
        assert(whole_of(run, units, k) =~= Seq::<Seq<Act>>::empty());
    }
}

/// One unit keeps it, of all the lives.
#[verifier::spinoff_prover]
proof fn lemma_off_all(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        fs.len() == w.ls.len(),
        forall|j: int| 0 <= j < fs.len() ==> off_road(h, #[trigger] fs[j]),
    ensures
        forall|j: int| 0 <= j < whole_next(old, u, new, w, w2, fs).len() ==> off_road(h, #[trigger] whole_next(old, u, new, w, w2, fs)[j]),
{
    assert(world_ok(new, w2)) by {
        reveal(road_facts);
        reveal(unit_at);
    }
    assert(whole_next(old, u, new, w, w2, fs).len() == w2.ls.len()) by {
        reveal(whole_next);
    }
    assert forall|j: int| 0 <= j < whole_next(old, u, new, w, w2, fs).len() implies off_road(h, #[trigger] whole_next(old, u, new, w, w2, fs)[j]) by {
        lemma_off_unit(h, old, u, new, w, w2, fs, j);
    }
}

/// `off_road` of each life's acts (opaque: the step's two quantifiers, over one view and the next, feed each other).
#[verifier::opaque]
spec fn all_off(h: Seq<Ev>, fs: Seq<Seq<Act>>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> off_road(h, #[trigger] fs[j])
}

/// `lemma_road_facts`, its terms handed back as values (rlimit).
#[verifier::spinoff_prover]
proof fn lemma_road_vals(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> (r: (SpecServer, Unit, SpecServer, World, World, Seq<Seq<Act>>))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        r.5 == whole_of(run, units, i),
        whole_of(run, units, i + 1) == whole_next(r.0, r.1, r.2, r.3, r.4, r.5),
        road_facts(h, r.0, r.1, r.2, r.3, r.4, r.5),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_road_facts(h, cfg, run, units, i);
    (run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i))
}

/// `lemma_off_all`, of the opaque predicate (rlimit).
#[verifier::spinoff_prover]
proof fn lemma_off_next(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        all_off(h, fs),
    ensures
        all_off(h, whole_next(old, u, new, w, w2, fs)),
{
    assert(fs.len() == w.ls.len()) by {
        reveal(road_facts);
        reveal(wholes);
    }
    assert forall|v: int| 0 <= v < fs.len() implies off_road(h, #[trigger] fs[v]) by {
        reveal(all_off);
    }
    lemma_off_all(h, old, u, new, w, w2, fs);
    assert(all_off(h, whole_next(old, u, new, w, w2, fs))) by {
        reveal(all_off);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_off_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        all_off(h, whole_of(run, units, i)),
    ensures
        all_off(h, whole_of(run, units, i + 1)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let r = lemma_road_vals(h, cfg, run, units, i);
    lemma_off_next(h, r.0, r.1, r.2, r.3, r.4, r.5);
}

} // verus!
