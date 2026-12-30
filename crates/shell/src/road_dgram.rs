//! The road step of a datagram, of the acts alone (RFC 9000 §9.3; row mm-path-act item 4; docs/areas/cl-recpaths.md). Only the last
//! packet a datagram adds can be a 1-RTT one, so only it can move the connection; where it does not say where the server went, a
//! `Path` act after it does (`pathed::pathed`).
use vstd::prelude::*;

use crate::exact::*;
use crate::gone_paths::open_one;
use crate::h3_told::{is_said, lemma_said_kind};
use crate::home_rtt::{lemma_next_pathed, lemma_same_who};
use crate::home_unit::{acts_as, hears};
use crate::judged_run::unit_at;
use crate::paths_heard::lemma_dg_short;
use crate::heard_step::{kept_at, stash_told};
use crate::home_unit::lemma_pumped_is;
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_link::pkts_told;
use crate::paths_run::lemma_was_open;
use crate::refused_when::lemma_open_refused;
use crate::when_came::lemma_hist_at;
use crate::challenged::lemma_leader;
use crate::heard::kept;
use crate::heard_step::heard_ok;
use crate::heard_step::act_of;
use crate::lives::led;
use crate::wrote::leader;
use crate::road_upto::{lemma_active_address, road_view};
use crate::road_held::{all_hold, holds_active, lemma_hold_upto};
use crate::roads::{lemma_plains_told, lemma_road_facts, plains, road_facts};
use quic::h3s_event::AppEvent;
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::{pump_step, receive_step, stash_path};
use crate::amps::amps_told;
use quic::api_spec::followed::rx_followed;
use quictls::followed::{lemma_followed_pump, lemma_followed_receive};
use crate::strip::is_rec;
use crate::why_run::{all_led, lemma_led_known};
use crate::woven::*;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::route::ConnId;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::one_short::short_at_end;

use crate::calm_road::{calm_from, lemma_calm_path};
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::road_units::{calms, lemma_calm_road};
use crate::theorem::*;
use quic::payload::PacketKind;

verus! {

/// What a datagram may put after the acts `b` of a connection it leaves open: nothing sent, refused or dropped, no clock read and no
/// `Path` act yet; and after a 1-RTT packet no other packet.
pub open spec fn heard_acts(b: Seq<Act>, a: Seq<Act>) -> bool {
    &&& b.is_prefix_of(a)
    &&& forall|i: int|
        b.len() <= i < a.len() ==> !((#[trigger] a[i]) is Sent || a[i] is Refused || a[i] is Dropped || a[i] is Tick || a[i] is Path)
    &&& forall|i: int, j: int|
        b.len() <= i < j < a.len() && (#[trigger] a[i]) is Opened && (#[trigger] a[j]) is Opened ==> !(a[i]->Opened_p.kind is OneRtt)
}

/// Where the path the acts were on has not failed as the datagram arrives, they are on the server's afterwards, or hold it failed.
#[verifier::spinoff_prover]
pub proof fn lemma_heard_road(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, from: Addr, to: Addr)
    requires
        b.len() > 0,
        heard_acts(b, a),
        from == current_path(h, cfg, l, b),
        !path_failed(h, cfg, l, b, from),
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
    if m == 0 {
        assert(calm_from(h, from, a, n));
        lemma_calm_path(h, cfg, l, b, a);
    } else {
        // the acts before the last packet: no 1-RTT packet among them
        let p = a.take(m - 1);
        assert(a[m - 1] is Opened);
        assert forall|i: int| n <= i < p.len() implies crate::calm_road::calm_act(h, from, #[trigger] p[i]) by {
            assert(p[i] == a[i]);
            if a[i] is Opened {
                assert(!(a[i]->Opened_p.kind is OneRtt));
            }
        }
        assert(b.is_prefix_of(p)) by {
            assert(p.take(n) =~= b);
        }
        lemma_calm_path(h, cfg, l, b, p);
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
            assert(t.len() >= 2);
            assert(to == current_path(h, cfg, l, t) || path_failed(h, cfg, l, t, to)) by {
                if !follows(t) {
                    assert(went(h, a, n, from) == from) by {
                        lemma_went_none(h, p, n, from);
                    }
                }
            }
            assert(calms(h, frames_in(h, t), t, a, to)) by {
                assert forall|i: int| t.len() <= i < a.len() implies crate::road_units::calm(h, frames_in(h, t), #[trigger] a[i], to) by {
                    assert(!(a[i] is Opened));
                }
            }
            lemma_calm_road(h, cfg, l, t, a, to);
        }
    }
}

/// The acts after the last packet move nothing.
#[verifier::spinoff_prover]
proof fn lemma_went_stops(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, m: int)
    requires
        0 <= n < m <= a.len(),
        a[m - 1] is Opened,
        forall|i: int| m <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        went(h, a, n, from) == if follows(a.take(m)) {
            ev_peer(h[a[m - 1]->Opened_at])
        } else {
            went(h, a.take(m - 1), n, from)
        },
    decreases a.len(),
{
    if m == a.len() {
        assert(a.take(m) =~= a);
        assert(a.drop_last() =~= a.take(m - 1));
    } else {
        let c = a.drop_last();
        assert(a[a.len() - 1] == a.last());
        assert(c.take(m) =~= a.take(m));
        assert(c.take(m - 1) =~= a.take(m - 1));
        assert forall|i: int| m <= i < c.len() implies !((#[trigger] c[i]) is Opened) by {
            assert(c[i] == a[i]);
        }
        lemma_went_stops(h, c, n, from, m);
    }
}

/// No 1-RTT packet, no move.
#[verifier::spinoff_prover]
proof fn lemma_went_none(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr)
    requires
        forall|i: int| 0 <= n <= i < a.len() && (#[trigger] a[i]) is Opened ==> !(a[i]->Opened_p.kind is OneRtt),
        0 <= n,
    ensures
        went(h, a, n, from) == from,
    decreases a.len(),
{
    if a.len() > 0 && a.len() > n {
        assert(a[a.len() - 1] == a.last());
        let c = a.drop_last();
        assert forall|i: int| 0 <= n <= i < c.len() && (#[trigger] c[i]) is Opened implies !(c[i]->Opened_p.kind is OneRtt) by {
            assert(c[i] == a[i]);
        }
        lemma_went_none(h, c, n, from);
    }
}

// =====================================================================================================================
// One unit of a run
// =====================================================================================================================

/// What the log's entries from the `n`th on put into the acts: packets and calls of TLS, and no packet after a 1-RTT one.
#[verifier::spinoff_prover]
proof fn lemma_log_heard(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n,
        k <= log.len(),
        short_at_end(log, n),
    ensures
        ({
            let xs = log_acts(log, n, k, at, r, m);
            &&& forall|t: int| 0 <= t < xs.len() ==> (#[trigger] xs[t]) is Opened || xs[t] is Refused || xs[t] is Tls
            &&& forall|t: int| 0 <= t < xs.len() && (#[trigger] xs[t]) is Opened ==> xs[t]->Opened_at == at
            &&& forall|a: int, b: int|
                0 <= a < b < xs.len() && (#[trigger] xs[a]) is Opened && (#[trigger] xs[b]) is Opened ==> !(xs[a]->Opened_p.kind is OneRtt)
            &&& forall|a: int|
                0 <= a < xs.len() && (#[trigger] xs[a]) is Opened ==> exists|e: int|
                    n <= e < k && (#[trigger] log[e]) is Got && log[e]->Got_p == xs[a]->Opened_p
        }),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_heard(log, n, k - 1, at, r, m);
        let ys = log_acts(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k, at, r, m);
        if kept(log[k - 1]) {
            let y = act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m));
            assert(xs == ys.push(y));
            assert forall|t: int| 0 <= t < xs.len() && (#[trigger] xs[t]) is Opened implies xs[t]->Opened_at == at by {
                if t < ys.len() {
                    assert(xs[t] == ys[t]);
                }
            }
            assert forall|a: int| 0 <= a < xs.len() && (#[trigger] xs[a]) is Opened implies exists|e: int|
                n <= e < k && (#[trigger] log[e]) is Got && log[e]->Got_p == xs[a]->Opened_p by {
                if a < ys.len() {
                    assert(xs[a] == ys[a]);
                } else {
                    assert(xs[a] == y);
                    assert(log[k - 1] is Got);
                }
            }
            assert forall|a: int, b: int|
                0 <= a < b < xs.len() && (#[trigger] xs[a]) is Opened && (#[trigger] xs[b]) is Opened implies !(xs[a]->Opened_p.kind is OneRtt) by {
                assert(xs[a] == ys[a]);
                if b < ys.len() {
                    assert(xs[b] == ys[b]);
                } else {
                    assert(xs[b] == y);
                    assert(log[k - 1] is Got);
                    let e = choose|e: int| n <= e < k - 1 && (#[trigger] log[e]) is Got && log[e]->Got_p == ys[a]->Opened_p;
                    reveal(short_at_end);
                }
            }
        }
    }
}

/// A datagram unit's acts of the connection it reaches: what the connection logged, then what HTTP/3 read and answered.
/// Where the datagram that a unit of slot `c` takes up sits in the history: a delivered one is its event, a pumped one the one kept.
pub open spec fn took_at(old: SpecServer, u: Unit, w: World, c: ConnId) -> int {
    if u is Pump {
        stash_ix(old.hist, w.owner, w.who[c], old.slots[c])
    } else {
        old.hist.len() as int
    }
}

/// A unit that takes up a datagram.
pub open spec fn takes(old: SpecServer, u: Unit, c: ConnId) -> bool {
    u is Datagram || u is Pump && old.slots[c].q.stash is Some
}

#[verifier::opaque]
pub open spec fn unit_zs(old: SpecServer, new: SpecServer, at: int, n: int, c: ConnId, zs: Seq<Act>) -> bool {
    exists|ys: Seq<Act>|
        #![trigger logged(old, new, at, n, c) + ys]
        zs == logged(old, new, at, n, c) + ys && forall|t: int| 0 <= t < ys.len() ==> is_said(#[trigger] ys[t])
}

/// The acts of the entries slot `c` logged in the unit.
pub open spec fn logged(old: SpecServer, new: SpecServer, at: int, n: int, c: ConnId) -> Seq<Act> {
    log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, at, draw_ix(old.hist), n as nat)
}

/// What the connection logged in a datagram unit is of the life it leads.
#[verifier::spinoff_prover]
proof fn lemma_unit_moved(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        takes(old, u, c),
        hears(old, u, new, c),
        old.slots.contains_key(c),
        world_ok(old, w),
        w.who.contains_key(c),
    ensures
        ({
            let m = moved_next(old, u, new, w);
            let j = w.who[c];
            &&& 0 <= j < w.ls.len() == m.ls.len()
            &&& m.who == w.who
            &&& m.ls[j].acts == w.ls[j].acts + logged(old, new, took_at(old, u, w, c), w.ls[j].acts.len() as int, c)
            &&& led(m, j)
            &&& leader(m, j) == c
        }),
{
    hide(log_acts);
    let j = w.who[c];
    assert(old.slots.dom().contains(c));
    assert(0 <= j < w.ls.len()) by {
        reveal(world_ok);
        assert(w.who.dom().contains(c));
    }
    lemma_leader(old, w, c);
    let m = moved_next(old, u, new, w);
    assert(m == heard_next(old, new, w, c, took_at(old, u, w, c), draw_ix(old.hist))) by {
        reveal(moved_next);
        reveal(hears);
    }
    assert(m.ls[j].acts =~= w.ls[j].acts + logged(old, new, took_at(old, u, w, c), w.ls[j].acts.len() as int, c) && m.who == w.who && m.ls.len() == w.ls.len());
    assert(led(m, j) && leader(m, j) == c) by {
        assert(led(w, j) && leader(w, j) == c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_zs(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        takes(old, u, c),
        hears(old, u, new, c),
        old.slots.contains_key(c),
        world_ok(old, w),
        w.who.contains_key(c),
        acts_as(w2, acts_next(old, u, new, w)),
    ensures
        ({
            let j = w.who[c];
            let n = w.ls[j].acts.len() as int;
            &&& n <= w2.ls[j].acts.len()
            &&& unit_zs(old, new, took_at(old, u, w, c), n, c, w2.ls[j].acts.skip(n))
        }),
{
    hide(log_acts);
    hide(said_acts);
    hide(world_ok);
    let j = w.who[c];
    lemma_unit_moved(old, u, new, w, c);
    let q = new.slots[c].q;
    let m = moved_next(old, u, new, w);
    let n = w.ls[j].acts.len() as int;
    let at = took_at(old, u, w, c);
    let xs = logged(old, new, at, n, c);
    let ys = said_acts(conn_in(old, c), q, m.ls[j].acts, taken_up(old, new));
    let v = acts_next(old, u, new, w);
    assert(v.ls.len() == m.ls.len() && v.ls[j].acts == m.ls[j].acts + ys) by {
        reveal(acts_next);
    }
    assert(w2.ls[j].acts == v.ls[j].acts);
    let zs = w2.ls[j].acts.skip(n);
    assert(zs =~= xs + ys);
    lemma_said_kind(conn_in(old, c), q, m.ls[j].acts, taken_up(old, new));
    assert(unit_zs(old, new, at, n, c, zs)) by {
        reveal(unit_zs);
        assert(zs == logged(old, new, at, n, c) + ys);
    }
}

/// ... so they are a `heard_tail`, where no packet of them was refused.
#[verifier::spinoff_prover]
proof fn lemma_zs_heard(old: SpecServer, new: SpecServer, at: int, n: int, c: ConnId, zs: Seq<Act>)
    requires
        0 <= n,
        unit_zs(old, new, at, n, c, zs),
        short_at_end(new.slots[c].q.log, old.slots[c].q.log.len() as int),
        forall|t: int| 0 <= t < zs.len() ==> !((#[trigger] zs[t]) is Refused),
    ensures
        heard_tail(zs),
        of_datagram(zs, at),
{
    reveal(unit_zs);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let xs = logged(old, new, at, n, c);
    let ys = choose|ys: Seq<Act>|
        #![trigger logged(old, new, at, n, c) + ys]
        zs == logged(old, new, at, n, c) + ys && forall|t: int| 0 <= t < ys.len() ==> is_said(#[trigger] ys[t]);
    lemma_log_heard(q.log, p.log.len() as int, q.log.len() as int, at, draw_ix(old.hist), n as nat);
    assert forall|t: int| 0 <= t < zs.len() implies plain_act(#[trigger] zs[t]) && (zs[t] is Opened ==> t < xs.len() && zs[t] == xs[t]) by {
        if t < xs.len() {
            assert(zs[t] == xs[t]);
        } else {
            assert(zs[t] == ys[t - xs.len()]);
            assert(is_said(ys[t - xs.len()]));
        }
    }
    assert(of_datagram(zs, at));
    assert forall|a: int, e: int| 0 <= a < e < zs.len() && (#[trigger] zs[a]) is Opened && (#[trigger] zs[e]) is Opened implies !(
    zs[a]->Opened_p.kind is OneRtt) by {
        assert(zs[a] == xs[a] && zs[e] == xs[e]);
    }
}

/// What a datagram unit puts after the acts of the connection it reaches, open after it, is `heard_acts`.
#[verifier::spinoff_prover]
proof fn lemma_unit_heard(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, b: Seq<Act>)
    requires
        takes(old, u, c),
        hears(old, u, new, c),
        old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        world_ok(old, w),
        w.who.contains_key(c),
        w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        heard_ok(new, w2),
        all_led(new, w2),
        short_at_end(new.slots[c].q.log, old.slots[c].q.log.len() as int),
        b.len() > 0,
    ensures
        ({
            let j = w.who[c];
            let q = new.slots[c].q.h3s.conn;
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            let a = woven(q.ld, new.slots[c].addrs, false, o, b, w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            &&& heard_acts(b, a)
            &&& forall|i: int| b.len() <= i < a.len() && (#[trigger] a[i]) is Opened ==> a[i]->Opened_at == took_at(old, u, w, c)
        }),
{
    let j = w.who[c];
    let n = w.ls[j].acts.len() as int;
    lemma_unit_zs(old, u, new, w, w2, c);
    let zs = w2.ls[j].acts.skip(n);
    assert forall|t: int| 0 <= t < zs.len() implies !((#[trigger] zs[t]) is Refused) by {
        assert(w2.ls[j].acts[n + t] == zs[t]);
        lemma_open_refused(new, w2, c, n + t);
    }
    let at = took_at(old, u, w, c);
    lemma_zs_heard(old, new, at, n, c, zs);
    let q = new.slots[c].q.h3s.conn;
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    lemma_woven_heard(q.ld, new.slots[c].addrs, o, b, zs);
    let a = woven(q.ld, new.slots[c].addrs, false, o, b, zs);
    assert forall|i: int| b.len() <= i < a.len() && (#[trigger] a[i]) is Opened implies a[i]->Opened_at == at by {
        lemma_woven_at(q.ld, new.slots[c].addrs, o, b, zs, at, i);
    }
}

/// The packets of `xs` are of the datagram `h[at]`.
pub open spec fn of_datagram(xs: Seq<Act>, at: int) -> bool {
    forall|t: int| 0 <= t < xs.len() && (#[trigger] xs[t]) is Opened ==> xs[t]->Opened_at == at
}

/// ... and stay so woven.
#[verifier::spinoff_prover]
proof fn lemma_woven_at(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, at: int, i: int)
    requires
        0 < b.len(),
        of_datagram(xs, at),
        heard_tail(xs),
        b.len() <= i < woven(r, addrs, false, o, b, xs).len(),
        woven(r, addrs, false, o, b, xs)[i] is Opened,
    ensures
        woven(r, addrs, false, o, b, xs)[i]->Opened_at == at,
{
    let n = xs.len() as int;
    lemma_weave_heard(r, addrs, o, b, xs, n);
    let a = weave(r, addrs, false, o, b, xs, n);
    let ys = run_acts(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int);
    lemma_steps_rec(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int);
    let g = woven(r, addrs, false, o, b, xs);
    assert(g == a + ys);
    if i >= a.len() {
        assert(g[i] == ys[i - a.len()]);
        assert(is_rec(ys[i - a.len()]));
    } else {
        assert(g[i] == a[i]);
        let t = choose|t: int|
            0 <= t < n && (#[trigger] xs[t]) is Opened && xs[t]->Opened_p == a[i]->Opened_p && xs[t]->Opened_at == a[i]->Opened_at;
    }
}

/// Nothing sent, refused or dropped, no clock read, no `Path` act.
pub open spec fn plain_act(x: Act) -> bool {
    !(x is Sent || x is Refused || x is Dropped || x is Tick || x is Path)
}

pub open spec fn heard_tail(xs: Seq<Act>) -> bool {
    &&& forall|t: int| 0 <= t < xs.len() ==> plain_act(#[trigger] xs[t])
    &&& forall|a: int, b: int| 0 <= a < b < xs.len() && (#[trigger] xs[a]) is Opened && (#[trigger] xs[b]) is Opened ==> !(xs[a]->Opened_p.kind is OneRtt)
}

/// Recovery's acts woven in change none of that.
#[verifier::spinoff_prover]
proof fn lemma_woven_heard(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 < b.len(),
        heard_tail(xs),
    ensures
        heard_acts(b, woven(r, addrs, false, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_weave_heard(r, addrs, o, b, xs, n);
    let a = weave(r, addrs, false, o, b, xs, n);
    assert(xs.take(n) =~= xs);
    lemma_steps_rec(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int);
    lemma_heard_rec(b, a, run_acts(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int));
}

/// Acts of recovery after `a` keep it.
#[verifier::spinoff_prover]
proof fn lemma_heard_rec(b: Seq<Act>, a: Seq<Act>, ys: Seq<Act>)
    requires
        heard_acts(b, a),
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]) && !(ys[i] is Path),
    ensures
        heard_acts(b, a + ys),
{
    let g = a + ys;
    assert(b.is_prefix_of(g)) by {
        assert(g.take(b.len() as int) =~= a.take(b.len() as int));
    }
    assert forall|i: int| b.len() <= i < g.len() implies plain_act(#[trigger] g[i]) && (g[i] is Opened ==> i < a.len() && g[i] == a[i]) by {
        if i < a.len() {
            assert(g[i] == a[i]);
        } else {
            assert(g[i] == ys[i - a.len()]);
            assert(is_rec(ys[i - a.len()]));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_weave_heard(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 < b.len(),
        0 <= n <= xs.len(),
        heard_tail(xs),
    ensures
        heard_acts(b, weave(r, addrs, false, o, b, xs, n)),
        // each packet of the acts woven so far is one of the first `n`
        forall|i: int|
            b.len() <= i < weave(r, addrs, false, o, b, xs, n).len() && (#[trigger] weave(r, addrs, false, o, b, xs, n)[i]) is Opened ==> exists|t: int|
                0 <= t < n && (#[trigger] xs[t]) is Opened && xs[t]->Opened_p == weave(r, addrs, false, o, b, xs, n)[i]->Opened_p && xs[t]->Opened_at == weave(
                    r, addrs, false, o, b, xs, n)[i]->Opened_at,
    decreases n,
{
    assert(heard_acts(b, b)) by {
        assert(b.take(b.len() as int) =~= b);
    }
    if n == 0 {
        let j = stop(r, false, o, xs, 0);
        lemma_steps_rec(r, addrs, o, j);
        lemma_heard_rec(b, b, run_acts(r, addrs, o, j));
        let g = weave(r, addrs, false, o, b, xs, 0);
        assert forall|i: int| b.len() <= i < g.len() implies !((#[trigger] g[i]) is Opened) by {
            assert(g[i] == run_acts(r, addrs, o, j)[i - b.len()]);
            assert(is_rec(run_acts(r, addrs, o, j)[i - b.len()]));
        }
    } else {
        lemma_weave_heard(r, addrs, o, b, xs, n - 1);
        let a = weave(r, addrs, false, o, b, xs, n - 1);
        let x = xs[n - 1];
        assert(plain_act(x));
        let (i0, j) = (stop(r, false, o, xs, n - 1), stop(r, false, o, xs, n));
        let ys = run_acts(r, addrs, i0, j);
        lemma_steps_rec(r, addrs, i0, j);
        let e = put(a, x);
        if !is_rec(x) {
            assert(moved(a, x) == moved(a, x));
            let y = moved(a, x);
            assert(plain_act(y) && (y is Opened <==> x is Opened) && (x is Opened ==> y->Opened_p == x->Opened_p && y->Opened_at == x->Opened_at));
            assert(e == a.push(y));
            assert(heard_acts(b, e)) by {
                assert(e.take(b.len() as int) =~= a.take(b.len() as int));
                assert forall|i: int| b.len() <= i < e.len() implies plain_act(#[trigger] e[i]) by {
                    if i < a.len() {
                        assert(e[i] == a[i]);
                    }
                }
                assert forall|i: int, t: int| b.len() <= i < t < e.len() && (#[trigger] e[i]) is Opened && (#[trigger] e[t]) is Opened implies !(
                e[i]->Opened_p.kind is OneRtt) by {
                    assert(e[i] == a[i]);
                    if t < a.len() {
                        assert(e[t] == a[t]);
                    } else {
                        let s = choose|s: int| 0 <= s < n - 1 && (#[trigger] xs[s]) is Opened && xs[s]->Opened_p == a[i]->Opened_p;
                        assert(x is Opened);
                        assert(!(xs[s]->Opened_p.kind is OneRtt));
                    }
                }
            }
        } else {
            assert(e == a);
        }
        lemma_heard_rec(b, e, ys);
        let g = weave(r, addrs, false, o, b, xs, n);
        assert(g == e + ys);
        assert forall|i: int| b.len() <= i < g.len() && (#[trigger] g[i]) is Opened implies exists|t: int|
            0 <= t < n && (#[trigger] xs[t]) is Opened && xs[t]->Opened_p == g[i]->Opened_p && xs[t]->Opened_at == g[i]->Opened_at by {
            if i >= e.len() {
                assert(g[i] == ys[i - e.len()]);
                assert(is_rec(ys[i - e.len()]));
            } else if i < a.len() {
                assert(g[i] == a[i]);
            } else {
                assert(g[i] == e[i]);
                assert(xs[n - 1] is Opened);
            }
        }
    }
}

/// Where the acts would have the connection is read off the history their packets are of.
#[verifier::spinoff_prover]
proof fn lemma_went_prefix(g: Seq<Ev>, h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr)
    requires
        g.is_prefix_of(h),
        forall|i: int| 0 <= n <= i < a.len() && (#[trigger] a[i]) is Opened ==> 0 <= a[i]->Opened_at < g.len(),
        0 <= n,
    ensures
        went(g, a, n, from) == went(h, a, n, from),
    decreases a.len(),
{
    if a.len() > 0 && a.len() > n {
        assert(a[a.len() - 1] == a.last());
        if follows(a) {
            let at = a.last()->Opened_at;
            assert(g[at] == h[at]);
        } else {
            let c = a.drop_last();
            assert forall|i: int| 0 <= n <= i < c.len() && (#[trigger] c[i]) is Opened implies 0 <= c[i]->Opened_at < g.len() by {
                assert(c[i] == a[i]);
            }
            lemma_went_prefix(g, h, c, n, from);
        }
    }
}

/// What a run holds of one of its units.
#[verifier::spinoff_prover]
proof fn lemma_unit_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        ({
            let (old, u, new) = (run[k], units[k], run[k + 1]);
            let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
            &&& unit_at(h, old, u, new, w, w2)
            &&& acts_as(w2, acts_next(old, u, new, w))
            &&& heard_ok(old, w) && heard_ok(new, w2)
            &&& all_led(new, w2)
            &&& amps_told(h, old, w) && amps_told(h, new, w2)
            &&& world_ok(old, w) && world_ok(new, w2)
            &&& wholes(w.ls, whole_of(run, units, k))
            &&& wholes(w2.ls, whole_next(old, u, new, w, w2, whole_of(run, units, k)))
        }),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    lemma_road_facts(h, cfg, run, units, k);
    reveal(road_facts);
    lemma_led_known(h, cfg, run, units, k + 1);
    assert(world_ok(run[k], led_of(run, units, k).0) && world_ok(run[k + 1], led_of(run, units, k + 1).0)) by {
        reveal(unit_at);
    }
}

/// No packet opened, no packet more.
proof fn lemma_plains_none(g: Seq<Act>, n: int)
    requires
        0 <= n <= g.len(),
        forall|i: int| n <= i < g.len() ==> !((#[trigger] g[i]) is Opened),
    ensures
        plains(g) == plains(g.take(n)),
    decreases g.len(),
{
    if n == g.len() {
        assert(g.take(n) =~= g);
    } else {
        let c = g.drop_last();
        assert(g[g.len() - 1] == g.last());
        assert forall|i: int| n <= i < c.len() implies !((#[trigger] c[i]) is Opened) by {
            assert(c[i] == g[i]);
        }
        lemma_plains_none(c, n);
        assert(c.take(n) =~= g.take(n));
    }
}

/// A kept datagram that opened nothing left the server's path, and a pump leaves the addresses.
#[verifier::spinoff_prover]
proof fn lemma_pump_path(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        u is Pump,
        hears(old, u, new, c),
        unit_ok(old, u, new),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        rx_pkts(old.slots[c].q.h3s.conn).len() == rx_pkts(new.slots[c].q.h3s.conn).len(),
    ensures
        new.slots[c].addrs == old.slots[c].addrs,
        new.slots[c].q.h3s.conn.paths.paths.active_spec() == old.slots[c].q.h3s.conn.paths.paths.active_spec(),
{
    let (s, t) = (old.slots[c], new.slots[c]);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    crate::home_unit::lemma_pumped_is(old, u, new);
    let x = pumped(old, u, new);
    assert(x.0 == c) by {
        reveal(hears);
    }
    let path = match stash_path(s.q) {
        Some(p) => p,
        None => 0,
    };
    lemma_followed_pump(s.q, now, rnd, t.q, x.1, x.2, path);
    assert(rx_followed(s.q.h3s.conn, t.q.h3s.conn, path));
    reveal(rx_followed);
    assert(rx_pkts(s.q.h3s.conn).len() == s.q.h3s.conn.rx_log.len() && rx_pkts(t.q.h3s.conn).len() == t.q.h3s.conn.rx_log.len());
}

/// A datagram that opened nothing left the server's path (`rx_followed`), and the address it has for it.
#[verifier::spinoff_prover]
proof fn lemma_road_opens(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, gs: Seq<Seq<Act>>,
    c: ConnId, n: int)
    requires
        takes(old, u, c),
        unit_ok(old, u, new),
        hears(old, u, new, c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        w.who.contains_key(c) && w2.who.contains_key(c),
        world_ok(old, w) && world_ok(new, w2),
        heard_ok(old, w) && heard_ok(new, w2),
        amps_told(h, old, w) && amps_told(h, new, w2),
        wholes(w.ls, fs),
        wholes(w2.ls, gs),
        0 <= n <= gs[w2.who[c]].len(),
        gs[w2.who[c]].take(n) == fs[w.who[c]],
        old.slots[c].addrs.contains_key(old.slots[c].q.h3s.conn.paths.paths.active_spec()),
    ensures
        road(new, c) == road(old, c) && new.slots[c].q.h3s.conn.paths.paths.active_spec() == old.slots[c].q.h3s.conn.paths.paths.active_spec()
            || exists|i: int| n <= i < gs[w2.who[c]].len() && (#[trigger] gs[w2.who[c]][i]) is Opened,
{
    let g = gs[w2.who[c]];
    if !(exists|i: int| n <= i < g.len() && (#[trigger] g[i]) is Opened) {
        lemma_plains_told(h, cfg, old, w, fs, c);
        lemma_plains_told(h, cfg, new, w2, gs, c);
        lemma_plains_none(g, n);
        let (s, t) = (old.slots[c], new.slots[c]);
        assert(rx_pkts(s.q.h3s.conn).len() == s.q.h3s.conn.rx_log.len() && rx_pkts(t.q.h3s.conn).len() == t.q.h3s.conn.rx_log.len());
        if u is Pump {
            lemma_pump_path(old, u, new, c);
        } else {
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            assert(delivered(old, c, d, from, now, rnd, new)) by {
                reveal(hears);
            }
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, t) && #[trigger] receive_step(s.q, d, path, now, rnd, t.q, ev);
            lemma_followed_receive(s.q, d, path, now, rnd, t.q, ev);
            assert(rx_followed(s.q.h3s.conn, t.q.h3s.conn, path));
            reveal(rx_followed);
        }
    }
}

/// What `unit_at` says of the histories.
#[verifier::spinoff_prover]
proof fn lemma_unit_hists(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_at(h, old, u, new, w, w2),
    ensures
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
{
    reveal(unit_at);
}

/// The datagram taken up is before the end of the history after the unit, which the run's history continues.
#[verifier::spinoff_prover]
proof fn lemma_hears_grows(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        u is Pump ==> heard_ok(old, w),
        takes(old, u, c),
        hears(old, u, new, c),
        old.slots.contains_key(c),
        w.who.contains_key(c),
    ensures
        0 <= took_at(old, u, w, c) < new.hist.len(),
        new.hist.is_prefix_of(h),
{
    lemma_unit_hists(h, old, u, new, w, w2);
    if u is Pump {
        let (j, slot) = (w.who[c], old.slots[c]);
        assert(stash_told(old.hist, w.owner, j, slot)) by {
            reveal(heard_ok);
        }
        lemma_stash_ix(old.hist, w.owner, j, slot);
        assert(kept_at(old.hist, w.owner, j, slot, stash_ix(old.hist, w.owner, j, slot)));
    } else {
        assert(old.hist.len() < new.hist.len()) by {
            reveal(unit_at);
            reveal(hears);
        }
    }
}

/// Of a pump as of a delivered datagram (`paths_heard::lemma_dg_short`): only the last packet it enters can be a 1-RTT one.
#[verifier::spinoff_prover]
proof fn lemma_pg_short(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Pump,
        hears(run[k], units[k], run[k + 1], c),
        led_of(run, units, k).0.who.contains_key(c),
        unit_ok(run[k], units[k], run[k + 1]),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        short_at_end(run[k + 1].slots[c].q.log, run[k].slots[c].q.log.len() as int),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_pumped_is(old, u, new);
    assert(pumped(old, u, new).0 == c) by {
        reveal(hears);
    }
    let (d, ev, prog) = pumped(old, u, new);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let v1 = quictls::qsg::rans::lemma_ran_pump(p, now, rnd, q, ev, prog);
    assert(log_ext(p.log, q.log));
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    assert(pkts_told(p)) by {
        reveal(crate::client_reset::life_like);
    }
    quictls::pkts_run::lemma_pump_short(p, now, rnd, q, ev, prog);
}

/// What a datagram unit makes of the acts `b`: its own `a` after them, and `g`, those with the `Path` act where they need one.
#[verifier::opaque]
pub open spec fn unit_made(hn: Seq<Ev>, h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, from: Addr, to: Addr, g: Seq<Act>) -> bool {
    &&& heard_acts(b, a)
    &&& forall|i: int| b.len() <= i < a.len() && (#[trigger] a[i]) is Opened ==> 0 <= a[i]->Opened_at < hn.len()
    &&& hn.is_prefix_of(h)
    &&& g == pathed(hn, a, b.len() as int, from, to)
    &&& moved_by_packet(g, b.len() as int, from, to)
}

/// `unit_made`, for some acts of the unit's own, of the unit `k` of a run.
#[verifier::opaque]
pub open spec fn unit_done(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    exists|a: Seq<Act>|
        #[trigger] unit_made(run[k + 1].hist, h, whole_of(run, units, k)[j], a, road(run[k], c), road(run[k + 1], c), whole_of(run, units, k + 1)[j])
}

/// The road step's end: the acts after the unit, on the server's path or holding it failed.
#[verifier::spinoff_prover]
proof fn lemma_done_road(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        unit_done(h, run, units, k, c),
        ({
            let b = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            &&& b.len() > 0
            &&& road(run[k], c) == current_path(h, cfg, l, b)
            &&& !path_failed(h, cfg, l, b, road(run[k], c))
        }),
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
    let a = choose|a: Seq<Act>| #[trigger] unit_made(run[k + 1].hist, h, b, a, from, to, g);
    lemma_pathed_on(run[k + 1].hist, h, cfg, l, b, a, from, to, g);
}

/// The whole acts of the connection a datagram unit reaches: its own `heard_acts`, with the `Path` act where they need one.
#[verifier::spinoff_prover]
proof fn lemma_unit_pathed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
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
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            &&& led_of(run, units, k + 1).0.who[c] == j
            &&& run[k + 1].slots.contains_key(c)
            &&& run[k + 1].slots[c].addrs.contains_key(run[k + 1].slots[c].q.h3s.conn.paths.paths.active_spec())
            &&& unit_done(h, run, units, k, c)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = w.who[c];
    let fs = whole_of(run, units, k);
    let b = fs[j];
    lemma_unit_facts(h, cfg, run, units, k);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_was_open(h, cfg, run, units, k, c);
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    assert(run[k + 1].slots.contains_key(c));
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    lemma_hold_upto(h, cfg, run, units, k + 1);
    assert(holds_active(run[k + 1].slots[c].q)) by {
        reveal(all_hold);
    }
    lemma_active_address(h, cfg, run, units, k + 1, c);
    assert(on_road(old, new, c));
    let q = new.slots[c].q.h3s.conn;
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let a = woven(q.ld, new.slots[c].addrs, false, o, b, w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    if u is Pump {
        assert(unit_ok(old, u, new)) by {
            reveal(unit_at);
        }
        lemma_pg_short(h, cfg, run, units, k, c);
    } else {
        lemma_dg_short(h, cfg, run, units, k, c);
    }
    lemma_unit_heard(old, u, new, w, w2, c, b);
    lemma_hist_at(h, cfg, run, units, k + 1);
    if u is Pump {
        crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    }
    lemma_hears_grows(h, old, u, new, w, w2, c);
    let gs = whole_next(old, u, new, w, w2, fs);
    assert(whole_of(run, units, k + 1) == gs) by {
        lemma_whole_step(run, units, k);
    }
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    lemma_unit_opens(h, cfg, old, u, new, w, w2, fs, gs, c, a);
    assert(unit_made(new.hist, h, b, a, road(old, c), road(new, c), whole_of(run, units, k + 1)[j])) by {
        reveal(unit_made);
    }
    assert(unit_done(h, run, units, k, c)) by {
        reveal(unit_done);
    }
}

/// The path stayed, or the acts `g` hold a packet opened from the `n`th on.
#[verifier::opaque]
pub open spec fn moved_by_packet(g: Seq<Act>, n: int, from: Addr, to: Addr) -> bool {
    to == from || exists|i: int| n <= i < g.len() && (#[trigger] g[i]) is Opened
}

/// A datagram unit that changes the server's path puts an opened packet into the acts.
#[verifier::spinoff_prover]
proof fn lemma_unit_opens(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, gs: Seq<Seq<Act>>,
    c: ConnId, a: Seq<Act>)
    requires
        takes(old, u, c),
        unit_ok(old, u, new),
        hears(old, u, new, c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        world_ok(old, w) && world_ok(new, w2),
        heard_ok(old, w) && heard_ok(new, w2),
        amps_told(h, old, w) && amps_told(h, new, w2),
        wholes(w.ls, fs),
        wholes(w2.ls, gs),
        old.slots[c].addrs.contains_key(old.slots[c].q.h3s.conn.paths.paths.active_spec()),
        heard_acts(fs[w.who[c]], a),
        gs[w.who[c]] == pathed(new.hist, a, fs[w.who[c]].len() as int, road(old, c), road(new, c)),
    ensures
        moved_by_packet(gs[w.who[c]], fs[w.who[c]].len() as int, road(old, c), road(new, c)),
{
    let j = w.who[c];
    let b = fs[j];
    let n = b.len() as int;
    let g = gs[j];
    assert(a.take(n) =~= b);
    assert(n <= g.len() && g.take(n) =~= b) by {
        reveal(pathed);
        lemma_last_opened(a, n);
    }
    lemma_road_opens(h, cfg, old, u, new, w, w2, fs, gs, c, n);
    assert(moved_by_packet(g, n, road(old, c), road(new, c))) by {
        reveal(moved_by_packet);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_whole_step(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        0 <= k,
    ensures
        whole_of(run, units, k + 1) == whole_next(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, whole_of(run, units, k)),
{
    reveal(whole_of);
}

/// The road step of a datagram, delivered or kept and pumped, that found the connection on the path where the acts had it, that path not failed by them: of a
/// datagram that moves the connection, adds a path, or neither.
#[verifier::spinoff_prover]
pub proof fn lemma_road_datagram(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        takes(run[k], units[k], c),
        hears(run[k], units[k], run[k + 1], c),
        open_one(run, units, k, c),
        open_one(run, units, k + 1, c),
        road_view(h, cfg, ls, run, units, k, c),
        ({
            let j = led_of(run, units, k).0.who[c];
            let b = whole_of(run, units, k)[j];
            &&& b.len() > 0
            &&& road(run[k], c) == current_path(h, cfg, ls[j], b)
            &&& !path_failed(h, cfg, ls[j], b, road(run[k], c))
        }),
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
    let b = whole_of(run, units, k)[j];
    let (from, to) = (road(run[k], c), road(run[k + 1], c));
    lemma_view_address(h, cfg, ls, run, units, k, c);
    lemma_unit_pathed(h, cfg, run, units, k, c);
    lemma_done_road(h, cfg, ls[j], run, units, k, c);
    let g = whole_of(run, units, k + 1)[j];
    lemma_view_made(h, cfg, ls, run, units, k + 1, c, j, g);
}

#[verifier::spinoff_prover]
proof fn lemma_view_address(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        road_view(h, cfg, ls, run, units, k, c),
    ensures
        run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
{
}

#[verifier::spinoff_prover]
proof fn lemma_view_made(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, g: Seq<Act>)
    requires
        j == led_of(run, units, k).0.who[c],
        g == whole_of(run, units, k)[j],
        run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec()),
        road(run[k], c) == current_path(h, cfg, ls[j], g) || path_failed(h, cfg, ls[j], g, road(run[k], c)),
    ensures
        road_view(h, cfg, ls, run, units, k, c),
{
    hide(led_of);
    hide(whole_of);
    hide(current_path);
    hide(path_failed);
}

/// The acts `g` of the life after the unit, on the server's path or holding it failed.
#[verifier::spinoff_prover]
proof fn lemma_pathed_on(hn: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, from: Addr, to: Addr, g: Seq<Act>)
    requires
        b.len() > 0,
        from == current_path(h, cfg, l, b),
        !path_failed(h, cfg, l, b, from),
        unit_made(hn, h, b, a, from, to, g),
    ensures
        to == current_path(h, cfg, l, g) || path_failed(h, cfg, l, g, to),
{
    hide(current_path);
    hide(path_failed);
    reveal(unit_made);
    assert(b.len() <= a.len()) by {
        assert(heard_acts(b, a));
    }
    assert(to == from || exists|i: int| b.len() <= i < g.len() && (#[trigger] g[i]) is Opened) by {
        reveal(moved_by_packet);
    }
    lemma_pathed_road(hn, h, a, b.len() as int, from, to, g);
    lemma_heard_road(h, cfg, l, b, a, from, to);
}

#[verifier::spinoff_prover]
proof fn lemma_pathed_road(hn: Seq<Ev>, h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr, g: Seq<Act>)
    requires
        0 <= n <= a.len(),
        hn.is_prefix_of(h),
        forall|i: int| n <= i < a.len() && (#[trigger] a[i]) is Opened ==> 0 <= a[i]->Opened_at < hn.len(),
        g == pathed(hn, a, n, from, to),
        to == from || exists|i: int| n <= i < g.len() && (#[trigger] g[i]) is Opened,
    ensures
        g == pathed(h, a, n, from, to),
        last_opened(a, n) == 0 ==> to == from,
{
    lemma_went_prefix(hn, h, a, n, from);
    reveal(pathed);
    lemma_last_opened(a, n);
    if last_opened(a, n) == 0 && to != from {
        assert(g == a);
        let i = choose|i: int| n <= i < g.len() && (#[trigger] g[i]) is Opened;
        assert(a[i] is Opened);
    }
}

} // verus!
