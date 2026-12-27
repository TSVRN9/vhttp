//! `Act::Lapsed` in the whole lives (`woven::whole_of`; RFC 9000 §8.2.4, §9.3.2; carryover mm-path-act): each address it names has a
//! PATH_CHALLENGE out to it (`master::out_at`), and one that names the address the connection is on is followed by a `Path`, or the client
//! had proved that address before (`lapse_on`). How long the server waited for the answer is not said here (`act_ok::lapse_left`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{addrs_apart, amp_told, amps_told, ev_at, hs_from, is_hs_from, rx_at, slot_amp};
use crate::answered::*;
use crate::exact::*;
use crate::home_full::{goes_on, lemma_on_put_all, lemma_on_woven, puts_all, steps_all};
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::lawful::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::path_told::{lemma_only_new, lemma_paths_named, paths_named};
use crate::pathed::*;
use crate::roads::*;
use crate::sent_on::{lemma_run_is, lemma_steps_rec};
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use crate::waited_run::*;
use crate::woven::*;
use crate::wrote::leader;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::timed;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_step::*;
use quictls::path_still::*;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// After the acts `a` a challenge is out to each address of `of`.
#[verifier::opaque]
pub open spec fn all_out(h: Seq<Ev>, a: Seq<Act>, of: ISet<Addr>) -> bool {
    forall|y: Addr| #[trigger] of.contains(y) ==> exists|d: Seq<u8>| #[trigger] waiting(h, a, d, y)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// If act `n` of `f` gives up waits: each was out, and the connection leaves the address it is on at once, or the client had proved it.
#[verifier::opaque]
pub open spec fn lapse_on(h: Seq<Ev>, f: Seq<Act>, n: int) -> bool {
    f[n] matches Act::Lapsed { of } ==> {
        &&& all_out(h, f.take(n), of)
        &&& of.contains(on_path(h, f.take(n))) ==> (n + 1 < f.len() && f[n + 1] is Path) || proven(h, f.take(n), on_path(h, f.take(n)))
    }
}

#[verifier::opaque]
pub open spec fn all_lapsed(h: Seq<Ev>, f: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < f.len() ==> #[trigger] lapse_on(h, f, n)
}

/// More acts, of which one that gives up a wait does so by the rule.
proof fn lemma_lapsed_more(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>)
    requires
        b.is_prefix_of(g),
        all_lapsed(h, b),
        forall|n: int| b.len() <= n < g.len() ==> #[trigger] lapse_on(h, g, n),
    ensures
        all_lapsed(h, g),
{
    reveal(all_lapsed);
    assert forall|n: int| 0 <= n < g.len() implies #[trigger] lapse_on(h, g, n) by {
        if n < b.len() {
            assert(lapse_on(h, b, n));
            reveal(lapse_on);
            assert(g.take(b.len() as int) == b);
            assert(g[n] == b[n]);
            assert(g.take(n) =~= b.take(n));
            if n + 1 < b.len() {
                assert(g[n + 1] == b[n + 1]);
            }
        }
    }
}

/// An act that gives up no wait.
proof fn lemma_lapse_none(h: Seq<Ev>, f: Seq<Act>, n: int)
    requires
        f[n] matches Act::Lapsed { of } ==> of == ISet::<Addr>::empty(),
    ensures
        lapse_on(h, f, n),
{
    reveal(lapse_on);
    reveal(all_out);
}

// =====================================================================================================================
// The timer
// =====================================================================================================================

/// The Handshake packet that validated a path is among the acts of the whole life.
#[verifier::spinoff_prover]
proof fn lemma_hs_proven(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId, r: PathId, n: int)
    requires
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
        amps_told(h, s, w),
        wholes(w.ls, fs),
        0 <= n < tr(s.slots[c].q.h3s.conn.paths.paths, r).len(),
        tr(s.slots[c].q.h3s.conn.paths.paths, r)[n] is Validated,
    ensures
        proven(h, fs[w.who[c]], s.slots[c].addrs[r]),
{
    let j = w.who[c];
    let (a, f, k, m) = (w.ls[j].acts, fs[j], s.slots[c].q.h3s.conn, s.slots[c].addrs);
    let t = tr(k.paths.paths, r);
    assert(strip(f) == strip(a)) by {
        reveal(wholes);
    }
    assert(ev_at(h, a, k.rx_log, r, t[n], m) && forall|i: int| 0 <= i < k.rx_log.len() ==> rx_at(h, a, #[trigger] k.rx_log[i], m)) by {
        reveal(amps_told);
        assert(slot_amp(h, s, w, c));
        reveal(amp_told);
    }
    let i = choose|i: int| 0 <= i < k.rx_log.len() && #[trigger] hs_on(k.rx_log[i], r);
    assert(rx_at(h, a, k.rx_log[i], m));
    let e = choose|e: int| 0 <= e < a.len() && is_hs_from(h, #[trigger] a[e], m[r]);
    let z = lemma_place(f, a, e);
    assert(blank(f[z]) == blank(a[e]));
    assert(proves_at(h, f, z, m[r]));
}

/// The timer's step is the slot's whose wait it gave up.
proof fn lemma_timer_of(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, q: PathId) -> (ev: Seq<AppEvent>)
    requires
        unit_ok(old, u, new),
        u is Timer,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        unwaited(old, new, c, q),
    ensures
        timeout_step(old.slots[c].q, u->Timer_now, u->Timer_rnd.conn, new.slots[c].q, ev),
        new.slots[c].addrs == old.slots[c].addrs,
{
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(
            old,
            new,
            Some(e),
        ) && new.slots[e].addrs == old.slots[e].addrs;
    if e != c {
        assert(new.slots[c] == old.slots[c]);
    }
    ev
}

/// The waits given up were out.
#[verifier::spinoff_prover]
proof fn lemma_lapse_out(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>)
    requires
        conn_waited(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, b),
    ensures
        all_out(h, b, lapses(old, u, new, c)),
{
    let (of, k, m) = (lapses(old, u, new, c), old.slots[c].q.h3s.conn, old.slots[c].addrs);
    assert forall|y: Addr| #[trigger] of.contains(y) implies exists|d: Seq<u8>| #[trigger] waiting(h, b, d, y) by {
        let q = choose|q: PathId| #[trigger] unwaited(old, new, c, q) && m[q] == y;
        let d = (k.paths.paths.path(q).challenge->0).0;
        assert(asked_out(k, q, d));
        assert(waiting(h, b, d@, y)) by {
            reveal(conn_waited);
        }
    }
    reveal(all_out);
}

/// The connection stays where it gave up a wait: the client is there.
#[verifier::spinoff_prover]
proof fn lemma_lapse_stays(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
        amps_told(h, old, w),
        wholes(w.ls, fs),
        conn_waited(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, fs[w.who[c]]),
        addrs_apart(old.slots[c].addrs),
        trs_lawful(old.slots[c].q.h3s.conn),
        old.slots[c].q.h3s.conn.now <= u->Timer_now,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        on_road(old, new, c),
        lapses(old, u, new, c).contains(road(old, c)),
        road(new, c) == road(old, c),
        new.slots[c].q.h3s.conn.paths.paths.has(road_id(new.slots[c].q)),
    ensures
        proven(h, fs[w.who[c]], road(old, c)),
{
    let (a, b, m) = (old.slots[c].q, new.slots[c].q, old.slots[c].addrs);
    let r = road_id(a);
    let q = choose|q: PathId| #[trigger] unwaited(old, new, c, q) && m[q] == road(old, c);
    assert(q == r);
    let ev = lemma_timer_of(old, u, new, c, q);
    assert(road_id(b) == r);
    let n = lemma_stayed_proved(a, u->Timer_now, u->Timer_rnd.conn, b, ev);
    let t = tr(a.h3s.conn.paths.paths, r);
    if t[n] is Answered {
        assert(has_answer(t));
        reveal(conn_waited);
    } else {
        lemma_hs_proven(h, old, w, fs, c, r, n);
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// Acts woven into a life that the unit's timer gave up no wait of.
#[verifier::spinoff_prover]
proof fn lemma_unlapsed(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open ==> !w.who.contains_key(leader(w2, j)),
    ensures
        ({
            let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
            let g = whole_next(old, u, new, w, w2, fs)[j];
            &&& b.is_prefix_of(g)
            &&& forall|n: int| b.len() <= n < g.len() ==> !((#[trigger] g[n]) is Lapsed)
        }),
{
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    let g = whole_next(old, u, new, w, w2, fs)[j];
    let q = |y: Act| !is_silent(y);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
    }
    if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        let c = leader(w2, j);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new)) by {
            reveal(unit_at);
        }
        assert(new.slots.dom().contains(c) && !old.slots.dom().contains(c));
        lemma_only_new(old, u, new, c);
        let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
        crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
        lemma_steps_rec(r, m, 0, q);
        lemma_on_woven(r, m, u is Transmit, 0, b, xs, q);
    } else {
        assert(g == put_all(b, xs)) by {
            reveal(whole_next);
        }
        lemma_on_put_all(b, xs, q);
    }
    reveal(goes_on);
    assert forall|n: int| b.len() <= n < g.len() implies !((#[trigger] g[n]) is Lapsed) by {
        assert(q(g[n]));
    }
}

/// No open connection's clock is ahead of the timer's.
#[verifier::opaque]
pub open spec fn clocks_met(old: SpecServer, u: Unit) -> bool {
    u matches Unit::Timer { now, .. } ==> forall|c: ConnId| #[trigger] old.slots.contains_key(c) && old.slots[c].q.h3s.conn.v_phase_spec() is Open
        ==> old.slots[c].q.h3s.conn.now <= now
}

/// What one unit goes by.
#[verifier::opaque]
pub open spec fn lapse_facts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> bool {
    &&& wait_facts(h, old, u, new, w, w2, fs)
    &&& all_waited(h, old, w, fs)
    &&& paths_named(h, old, w, fs)
    &&& clocks_met(old, u)
}

/// A timer that gave up a wait of an open connection: where it put the act.
#[verifier::spinoff_prover]
proof fn lemma_lapsed_acts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        lapses(old, u, new, c) != ISet::<Addr>::empty(),
    ensures
        ({
            let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
            forall|n: int| b.len() <= n < g.len() && (#[trigger] g[n]) is Lapsed ==> {
                &&& n == b.len() && n > 0 && on_road(old, new, c) && g[n] == (Act::Lapsed { of: lapses(old, u, new, c) })
                &&& road(new, c) != road(old, c) ==> n + 1 < g.len() && g[n + 1] is Path
            }
        }),
{
    hide(lapses);
    let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
    let of = lapses(old, u, new, c);
    let a = unpathed(old, u, new, w, w2, fs, c);
    assert(unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(road_facts);
    }
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    if on_road(old, new, c) {
        reveal(pathed);
        let k = b.len() as int;
        let (from, to) = (road(old, c), road(new, c));
        if k > 0 {
            let l = turned(a, k, Act::Lapsed { of });
            assert forall|n: int| k < n < l.len() implies !is_silent(#[trigger] l[n]) by {
                assert(l[n] == a[n - 1]);
            }
            assert(l[k] == Act::Lapsed { of });
            if from != to {
                let z = turned(l, k + 1, Act::Path { to });
                assert(z[k] == l[k] && z[k + 1] == Act::Path { to });
                assert forall|n: int| k + 1 < n < z.len() implies !is_silent(#[trigger] z[n]) by {
                    assert(z[n] == l[n - 1]);
                }
            }
        }
    }
}

/// ... and that it stands there by the rule.
#[verifier::spinoff_prover]
proof fn lemma_lapse_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, n: int)
    requires
        lapse_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        fs[w.who[c]].is_prefix_of(whole_next(old, u, new, w, w2, fs)[w.who[c]]),
        lapses(old, u, new, c) != ISet::<Addr>::empty(),
        fs[w.who[c]].len() <= n < whole_next(old, u, new, w, w2, fs)[w.who[c]].len(),
    ensures
        lapse_on(h, whole_next(old, u, new, w, w2, fs)[w.who[c]], n),
{
    let j = w.who[c];
    let (b, g) = (fs[j], whole_next(old, u, new, w, w2, fs)[j]);
    let of = lapses(old, u, new, c);
    if g[n] is Lapsed {
        assert(road_facts(h, old, u, new, w, w2, fs) && wait_facts(h, old, u, new, w, w2, fs)) by {
            reveal(lapse_facts);
            reveal(wait_facts);
        }
        lemma_lapsed_acts(h, old, u, new, w, w2, fs, c);
        assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2) && amps_told(h, old, w) && wholes(w.ls, fs)) by {
            reveal(road_facts);
            reveal(unit_at);
        }
        assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
        assert(u is Timer) by {
            if !(u is Timer) {
                lemma_lapses_none(old, u, new, c);
            }
        }
        lemma_told_laws(h, old, u, new, w, w2, fs, c);
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
            crate::amps::lemma_unit_still(old, u, new, c);
            reveal(conn_fed);
            reveal(echoes_fed);
        }
        assert(conn_waited(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, b)) by {
            reveal(lapse_facts);
            reveal(all_waited);
        }
        assert(on_path(h, b) == road(old, c)) by {
            reveal(lapse_facts);
            reveal(paths_named);
        }
        assert(old.slots[c].q.h3s.conn.now <= u->Timer_now) by {
            reveal(lapse_facts);
            reveal(clocks_met);
        }
        assert(g.take(b.len() as int) == b);
        lemma_lapse_out(h, old, u, new, c, b);
        if of.contains(road(old, c)) && road(new, c) == road(old, c) {
            assert(new.slots[c].q.h3s.conn.paths.paths.has(road_id(new.slots[c].q))) by {
                reveal(wait_facts);
                reveal(crate::slot_paths::slots_on_paths);
                assert(crate::slot_paths::slot_on_paths(new.slots[c]));
                quic::api_spec::conn_paths::lemma_conn_paths(new.slots[c].q.h3s.conn);
                assert(new.slots[c].addrs.dom().contains(road_id(new.slots[c].q)));
            }
            lemma_lapse_stays(h, old, u, new, w, fs, c);
        }
    }
    reveal(lapse_on);
}

#[verifier::spinoff_prover]
proof fn lemma_lapsed_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        lapse_facts(h, old, u, new, w, w2, fs),
        0 <= j < w2.ls.len(),
        j < w.ls.len() ==> all_lapsed(h, fs[j]),
    ensures
        all_lapsed(h, whole_next(old, u, new, w, w2, fs)[j]),
{
    hide(lapses);
    let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
    let g = whole_next(old, u, new, w, w2, fs)[j];
    assert(road_facts(h, old, u, new, w, w2, fs) && wait_facts(h, old, u, new, w, w2, fs)) by {
        reveal(lapse_facts);
        reveal(wait_facts);
    }
    assert(unit_at(h, old, u, new, w, w2)) by {
        reveal(road_facts);
    }
    let c = leader(w2, j);
    if led(w2, j) && new.slots[c].q.h3s.conn.v_phase_spec() is Open && w.who.contains_key(c) {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(world_ok(old, w)) by {
            reveal(unit_at);
        }
        lemma_new_said(h, old, u, new, w, w2, fs, c);
        assert(j < w.ls.len());
        assert forall|n: int| b.len() <= n < g.len() implies #[trigger] lapse_on(h, g, n) by {
            if lapses(old, u, new, c) == ISet::<Addr>::empty() {
                assert(g[n] matches Act::Lapsed { of } ==> of == ISet::<Addr>::empty()) by {
                    reveal(new_said);
                }
                lemma_lapse_none(h, g, n);
            } else {
                lemma_lapse_unit(h, old, u, new, w, w2, fs, c, n);
            }
        }
    } else {
        lemma_unlapsed(h, old, u, new, w, w2, fs, j);
        assert forall|n: int| b.len() <= n < g.len() implies #[trigger] lapse_on(h, g, n) by {
            assert(!(g[n] is Lapsed));
            lemma_lapse_none(h, g, n);
        }
    }
    assert(all_lapsed(h, b)) by {
        reveal(all_lapsed);
    }
    lemma_lapsed_more(h, b, g);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

#[verifier::spinoff_prover]
proof fn lemma_clocks(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        clocks_met(run[i], units[i]),
{
    hide(server_ok_run);
    let (s, u) = (run[i], units[i]);
    if let Unit::Timer { now, rnd } = u {
        assert(unit_turn(s, u) && run.len() == units.len() + 1);
        assert forall|c: ConnId| #[trigger] s.slots.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open implies s.slots[c].q.h3s.conn.now <= now by {
            crate::gone::lemma_over(h, cfg, run, units, i, c);
            reveal(crate::gone::state_told);
        }
    }
    reveal(clocks_met);
}

#[verifier::spinoff_prover]
pub proof fn lemma_lapse_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        lapse_facts(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_wait_facts(h, cfg, run, units, i);
    lemma_all_waited(h, cfg, run, units, i);
    lemma_paths_named(h, cfg, run, units, i);
    lemma_clocks(h, cfg, run, units, i);
    reveal(lapse_facts);
}

#[verifier::spinoff_prover]
pub proof fn lemma_lapsed_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        all_lapsed(h, whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        if j < led_of(run, units, i).0.ls.len() {
            lemma_lapsed_on(h, cfg, run, units, i, j);
        }
        lemma_lapse_facts(h, cfg, run, units, i);
        lemma_lapsed_unit(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i), j);
    }
}

/// Of each whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_lapsed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        all_lapsed(h, whole(run, units, ls)[j].acts),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
    lemma_run_is(h, cfg, run, units);
    lemma_lapsed_on(h, cfg, run, units, units.len() as int, j);
}

// =====================================================================================================================
// What `act_ok` asks of it
// =====================================================================================================================

/// Of the address `y` that act `Lapsed` names: `lapse_ok` but for the challenge being out.
#[verifier::opaque]
pub open spec fn waited_enough(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr) -> bool {
    (exists|d: Seq<u8>| #[trigger] waiting(h, a, d, y)) ==> lapse_ok(h, cfg, l, a, y)
}

/// A connection stays at an address that the client had proved, though its path is too small for a QUIC packet.
#[verifier::opaque]
pub open spec fn stays_small(h: Seq<Ev>, a: Seq<Act>) -> bool {
    left_stranded(h, a) && proven(h, a, on_path(h, a))
}

pub proof fn lemma_all_lapse(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        all_lapsed(h, l.acts),
        0 <= n < l.acts.len(),
        l.acts[n] matches Act::Lapsed { of } && forall|y: Addr| #[trigger] of.contains(y) ==> waited_enough(h, cfg, l, l.acts.take(n), y),
    ensures
        all_lapse(h, cfg, l, l.acts.take(n), l.acts[n]->of),
{
    hide(lapse_ok);
    let of = l.acts[n]->of;
    assert(all_out(h, l.acts.take(n), of)) by {
        reveal(all_lapsed);
        assert(lapse_on(h, l.acts, n));
        reveal(lapse_on);
    }
    assert forall|y: Addr| #[trigger] of.contains(y) implies lapse_ok(h, cfg, l, l.acts.take(n), y) by {
        reveal(all_out);
        reveal(waited_enough);
        assert(waited_enough(h, cfg, l, l.acts.take(n), y));
    }
    reveal(all_lapse);
}

/// No act but a `Path` comes where a connection is left stranded, but for a path too small.
#[verifier::spinoff_prover]
pub proof fn lemma_not_stranded(h: Seq<Ev>, f: Seq<Act>, n: int)
    requires
        all_lapsed(h, f),
        0 < n < f.len(),
        !(f[n] is Path),
        !stays_small(h, f.take(n)),
    ensures
        !left_stranded(h, f.take(n)),
{
    let a = f.take(n);
    if left_stranded(h, a) {
        reveal(left_stranded);
        reveal(on_path);
        assert(a.drop_last() =~= f.take(n - 1));
        assert(a.last() == f[n - 1]);
        assert(on_path(h, a) == on_path(h, f.take(n - 1)));
        assert(proven(h, f.take(n - 1), on_path(h, a))) by {
            reveal(all_lapsed);
            assert(lapse_on(h, f, n - 1));
            reveal(lapse_on);
        }
        assert(f.take(n - 1).is_prefix_of(a));
        lemma_proven_more(h, f.take(n - 1), a, on_path(h, a));
        reveal(stays_small);
    }
}

} // verus!
