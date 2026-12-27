//! `proved_fed::fed_more` of every unit of a run that sends nothing to a slot: what its acts, its timer and its packets are to the
//! connection's paths (RFC 9000 §8.2.4, §9.3, §12.4; carryover mm-path-act).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amps_told, lemma_log_kinds, lemma_unit_still, unsent_from};
use crate::exact::*;
use crate::h3_told::{is_said, lemma_moved, said_on, says};
use crate::heard::told_by;
use crate::heard_step::{heard_ok, slot_told};
use crate::home_full::{goes_on, lemma_on_put_all, lemma_on_woven, puts_all, steps_all};
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::kept_paths::paths_kept;
use crate::lapsed_run::*;
use crate::lawful::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::path_told::paths_named;
use crate::pathed::*;
use crate::proved::*;
use crate::proved_fed::*;
use crate::roads::*;
use crate::slot_paths::{addrs_apart, slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use crate::woven::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_left::unexpired;
use quic::api_spec::path_run::*;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::timed;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::followed::*;
use quictls::glue::TlsCall;
use quictls::path_still::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

// =====================================================================================================================
// No datagram but by a transmit
// =====================================================================================================================

/// The lives' places: what of `world_ok` the next lemmas use.
#[verifier::opaque]
pub open spec fn placed(s: SpecServer, w: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) == s.slots.contains_key(c)
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> 0 <= w.who[c] < w.ls.len()
    &&& forall|c: ConnId, d: ConnId| #[trigger] w.who.contains_key(c) && #[trigger] w.who.contains_key(d) && c != d ==> w.who[c] != w.who[d]
}

proof fn lemma_placed(s: SpecServer, w: World)
    requires
        world_ok(s, w),
    ensures
        placed(s, w),
{
    reveal(placed);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) == s.slots.contains_key(c) by {
        assert(w.who.dom().contains(c) == s.slots.dom().contains(c));
    }
}

/// The acts after the first `n`, which it still has, sent nothing.
pub open spec fn quiet_on(a: Seq<Act>, n: int) -> bool {
    n <= a.len() && unsent_from(a, n)
}

/// From `w` to `v` no life but `e` has a datagram more.
#[verifier::opaque]
pub open spec fn quiet_but(w: World, v: World, e: Option<int>) -> bool {
    &&& w.ls.len() <= v.ls.len()
    &&& forall|j: int| 0 <= j < v.ls.len() && e != Some(j) ==> quiet_on(#[trigger] v.ls[j].acts, if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 })
}

/// Slot `x`'s place.
proof fn lemma_placed_at(s: SpecServer, w: World, x: ConnId)
    requires
        placed(s, w),
    ensures
        w.who.contains_key(x) == s.slots.contains_key(x),
        w.who.contains_key(x) ==> 0 <= w.who[x] < w.ls.len(),
        forall|c: ConnId| w.who.contains_key(x) && #[trigger] w.who.contains_key(c) && c != x ==> w.who[c] != w.who[x],
{
    reveal(placed);
}

/// The slot that a transmit or a backlog step served was there, and one that went.
#[verifier::spinoff_prover]
proof fn lemma_served(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        u matches Unit::Transmit { slot, .. } ==> old.slots.contains_key(slot),
        u is Pump ==> old.slots.contains_key(pumped(old, u, new).0),
        u matches Unit::Slot { c } ==> old.slots.contains_key(c) || new.slots.contains_key(c),
{
    if u is Transmit {
        assert(sent_ok(old, u->Transmit_slot, u->Transmit_now, new));
    } else if u is Slot {
        assert(slot_step(old, u->Slot_c, new));
    } else if u is Pump {
        crate::home_unit::lemma_pumped_is(old, u, new);
    }
}

/// `moved_next`, for each of the units that move one life.
#[verifier::spinoff_prover]
proof fn lemma_moved_is(old: SpecServer, u: Unit, new: SpecServer, w: World)
    ensures
        u is Pump ==> moved_next(old, u, new, w) == heard_next(
            old,
            new,
            w,
            pumped(old, u, new).0,
            stash_ix(old.hist, w.owner, w.who[pumped(old, u, new).0], old.slots[pumped(old, u, new).0]),
            draw_ix(old.hist),
        ),
        u is Transmit ==> moved_next(old, u, new, w) == sent_next(old, new, w, u->Transmit_slot, u->Transmit_now),
        u is Datagram ==> moved_next(old, u, new, w) == dgram_next(old, u, new, w),
{
    reveal(moved_next);
}

/// Acts `xs` more on life `e`.
#[verifier::spinoff_prover]
proof fn lemma_quiet_more(w: World, v: World, e: int, xs: Seq<Act>, x: Option<int>)
    requires
        0 <= e < w.ls.len(),
        v.ls == w.ls.update(e, more(w.ls[e], xs)),
        x == Some(e) || unsent_from(xs, 0),
    ensures
        quiet_but(w, v, x),
{
    reveal(quiet_but);
    assert forall|j: int| 0 <= j < v.ls.len() && x != Some(j) implies quiet_on(#[trigger] v.ls[j].acts, w.ls[j].acts.len() as int) by {
        let (a, b) = (w.ls[j].acts, v.ls[j].acts);
        assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]) is Sent) by {
            if j == e {
                assert(b[i] == xs[i - a.len()]);
            }
        }
    }
}

/// Slot `x` logged what came: no datagram.
#[verifier::spinoff_prover]
proof fn lemma_quiet_heard(old: SpecServer, new: SpecServer, w: World, x: ConnId, at: int, r: int)
    requires
        0 <= w.who[x] < w.ls.len(),
    ensures
        quiet_but(w, heard_next(old, new, w, x, at, r), None),
{
    let (a, b) = (old.slots[x].q.log, new.slots[x].q.log);
    lemma_log_kinds(b, a.len() as int, b.len() as int, at, r, w.ls[w.who[x]].acts.len());
    lemma_quiet_more(w, heard_next(old, new, w, x, at, r), w.who[x], heard_more(w.ls[w.who[x]], a, b, at, r), None);
}

/// A slot made by a datagram has sent none.
#[verifier::spinoff_prover]
proof fn lemma_quiet_born(old: SpecServer, w: World, x: ConnId, q: SpecQuicServer, d: Seq<u8>, n: int, r: int)
    ensures
        quiet_but(w, born_next(old, w, x, life_of(q, d, n, r)), None),
{
    reveal(quiet_but);
    lemma_log_kinds(q.log, 1, q.log.len() as int, n, r, 0);
}

/// The clock ticks.
#[verifier::spinoff_prover]
proof fn lemma_quiet_tick(old: SpecServer, w: World)
    ensures
        quiet_but(w, tick_next(old, w), None),
        quiet_but(w, w, None),
{
    reveal(quiet_but);
}

/// What a unit did to the lives: it sent no datagram, if it is no transmit, and else only on the life of its slot.
#[verifier::spinoff_prover]
proof fn lemma_quiet_moved(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        placed(old, w),
        unit_ok(old, u, new),
    ensures
        quiet_but(w, moved_next(old, u, new, w), if u is Transmit { Some(w.who[u->Transmit_slot]) } else { None }),
{
    hide(unit_ok);
    lemma_served(old, u, new);
    if u is Transmit {
        lemma_quiet_tx(old, u, new, w);
    } else if u is Pump {
        lemma_quiet_pump(old, u, new, w);
    } else if u is Slot && !new.slots.contains_key(u->Slot_c) {
        lemma_placed_at(old, w, u->Slot_c);
        lemma_quiet_gone(old, u, new, w);
    } else if u is Datagram {
        lemma_quiet_dgram(old, u, new, w);
    } else {
        lemma_quiet_else(old, u, new, w);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_else(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        !(u is Datagram) && !(u is Transmit) && !(u is Pump),
        u matches Unit::Slot { c } ==> new.slots.contains_key(c),
    ensures
        quiet_but(w, moved_next(old, u, new, w), None),
{
    lemma_quiet_tick(old, w);
    reveal(moved_next);
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_pump(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        placed(old, w),
        u is Pump && old.slots.contains_key(pumped(old, u, new).0),
    ensures
        quiet_but(w, moved_next(old, u, new, w), None),
{
    hide(heard_next);
    hide(pumped);
    hide(stash_ix);
    hide(draw_ix);
    lemma_moved_is(old, u, new, w);
    let x = pumped(old, u, new).0;
    lemma_placed_at(old, w, x);
    lemma_quiet_heard(old, new, w, x, stash_ix(old.hist, w.owner, w.who[x], old.slots[x]), draw_ix(old.hist));
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_dgram(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        placed(old, w),
        u is Datagram,
    ensures
        quiet_but(w, moved_next(old, u, new, w), None),
{
    hide(route_spec);
    hide(delivered);
    hide(heard_next);
    hide(born_next);
    hide(life_of);
    hide(new_slot);
    hide(draw_ix);
    lemma_moved_is(old, u, new, w);
    lemma_quiet_tick(old, w);
    let (at, r, d) = (old.hist.len() as int, draw_ix(old.hist), u->Datagram_d);
    if let SpecRoute::Existing(x) = route_spec(old.route, d) {
        if old.slots.contains_key(x) {
            lemma_placed_at(old, w, x);
            lemma_quiet_heard(old, new, w, x, at, r);
        }
    }
    let x = new_slot(old, new);
    lemma_quiet_born(old, w, x, new.slots[x].q, d, at, r);
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_tx(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        placed(old, w),
        u is Transmit && old.slots.contains_key(u->Transmit_slot),
    ensures
        quiet_but(w, moved_next(old, u, new, w), Some(w.who[u->Transmit_slot])),
{
    let (x, now) = (u->Transmit_slot, u->Transmit_now);
    lemma_moved_is(old, u, new, w);
    lemma_placed_at(old, w, x);
    let xs = sent_acts(old.hist.len() as int, old.slots[x].q, new.slots[x].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, x, now, new));
    lemma_quiet_more(w, moved_next(old, u, new, w), w.who[x], xs, Some(w.who[x]));
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_gone(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        u is Slot && !new.slots.contains_key(u->Slot_c),
        0 <= w.who[u->Slot_c] < w.ls.len(),
    ensures
        quiet_but(w, moved_next(old, u, new, w), None),
{
    reveal(moved_next);
    lemma_quiet_more(w, moved_next(old, u, new, w), w.who[u->Slot_c], seq![Act::Gone { at: old.hist.len() as int }], None);
}

/// ... and puts none into its life.
#[verifier::spinoff_prover]
proof fn lemma_quiet_life(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w2.who.contains_key(c),
        u matches Unit::Transmit { slot, .. } ==> slot != c,
        w.who.contains_key(c) ==> w2.who[c] == w.who[c],
        !w.who.contains_key(c) ==> w2.who[c] == w.ls.len(),
    ensures
        0 <= w2.who[c] < w2.ls.len(),
        w.who.contains_key(c) ==> w.who[c] < w.ls.len() && w.ls[w.who[c]].acts.len() <= w2.ls[w2.who[c]].acts.len(),
        unsent_from(w2.ls[w2.who[c]].acts, if w.who.contains_key(c) { w.ls[w.who[c]].acts.len() as int } else { 0 }),
{
    hide(unit_ok);
    let j = w2.who[c];
    let v = moved_next(old, u, new, w);
    let e = acts_next(old, u, new, w);
    assert(placed(old, w) && placed(new, w2) && unit_ok(old, u, new)) by {
        reveal(unit_at);
        lemma_placed(old, w);
        lemma_placed(new, w2);
    }
    lemma_moved(old, u, new, w);
    lemma_placed_at(old, w, c);
    lemma_placed_at(new, w2, c);
    assert(said_on(v.ls[j], e.ls[j]));
    let n = if w.who.contains_key(c) { w.ls[j].acts.len() as int } else { 0 };
    lemma_quiet_moved(old, u, new, w);
    lemma_served(old, u, new);
    if u is Transmit {
        lemma_placed_at(old, w, u->Transmit_slot);
    }
    assert(quiet_on(v.ls[j].acts, n)) by {
        reveal(quiet_but);
    }
    let (a, b) = (v.ls[j].acts, e.ls[j].acts);
    assert(w2.ls[j].acts == b);
    assert forall|i: int| n <= i < b.len() implies !((#[trigger] b[i]) is Sent) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        } else {
            assert(is_said(b[i]));
        }
    }
}

/// Recovery's acts woven into acts that send nothing: none sends.
#[verifier::spinoff_prover]
proof fn lemma_quiet_woven(r: quic::api_spec::ld_run::LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
        unsent_from(xs, 0),
    ensures
        b.len() <= woven(r, m, tx, o, b, xs).len(),
        unsent_from(woven(r, m, tx, o, b, xs), b.len() as int),
{
    let q = |y: Act| !(y is Sent);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
    }
    assert(steps_all(r, m, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m);
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, m);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(is_rec(ys[i]));
        }
    }
    lemma_on_woven(r, m, tx, o, b, xs, q);
    let a = woven(r, m, tx, o, b, xs);
    reveal(goes_on);
    assert forall|i: int| b.len() <= i < a.len() implies !((#[trigger] a[i]) is Sent) by {
        assert(q(a[i]));
    }
}

/// ... nor into the whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_whole(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w2.who.contains_key(c),
        u matches Unit::Transmit { slot, .. } ==> slot != c,
        w.who.contains_key(c) ==> w2.who[c] == w.who[c],
        !w.who.contains_key(c) ==> w2.who[c] == w.ls.len(),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        unsent_from(whole_next(old, u, new, w, w2, fs)[w2.who[c]], if w.who.contains_key(c) { fs[w.who[c]].len() as int } else { 0 }),
{
    hide(lapses);
    let j = w2.who[c];
    let g = whole_next(old, u, new, w, w2, fs)[j];
    lemma_quiet_life(h, old, u, new, w, w2, c);
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(placed(old, w)) by {
        reveal(unit_at);
        lemma_placed(old, w);
    }
    lemma_placed_at(old, w, c);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let xs = w2.ls[j].acts.skip(n);
    assert(old.slots.contains_key(c) == w.who.contains_key(c));
    assert(0 <= o <= r.steps.len()) by {
        if w.who.contains_key(c) {
            lemma_unit_before(h, old, u, new, w, w2, c);
            reveal(quic::api_spec::ld_run::LdRun::grew);
        }
    }
    assert(unsent_from(xs, 0)) by {
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]) is Sent) by {
            assert(xs[i] == w2.ls[j].acts[n + i]);
        }
    }
    lemma_quiet_woven(r, m, u is Transmit, o, b, xs);
    let a = woven(r, m, u is Transmit, o, b, xs);
    if on_road(old, new, c) {
        let q = |y: Act| !(y is Sent);
        assert(forall|i: int| b.len() <= i < a.len() ==> q(#[trigger] a[i]));
        lemma_pathed_all(new.hist, a, b.len() as int, lapses(old, u, new, c), road(old, c), road(new, c), q);
        assert forall|i: int| b.len() <= i < g.len() implies !((#[trigger] g[i]) is Sent) by {
            assert(q(g[i]));
        }
    }
}

// =====================================================================================================================
// Where the acts of a path stand
// =====================================================================================================================

/// A `Path` that `pathed` put in stands behind a packet or the timer's act, and that one is the unit's first.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_at(h: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr)
    requires
        0 < n <= a.len(),
        forall|i: int| n <= i < a.len() ==> !is_silent(#[trigger] a[i]),
    ensures
        ({
            let g = pathed(h, a, n, of, from, to);
            &&& forall|i: int| n <= i < g.len() && (#[trigger] g[i]) is Path ==> i > n && (g[i - 1] is Opened || of != ISet::<Addr>::empty())
            &&& forall|i: int| n <= i < g.len() && (#[trigger] g[i]) is Lapsed ==> i == n && of != ISet::<Addr>::empty()
            &&& of != ISet::<Addr>::empty() ==> n < g.len() && g[n] == (Act::Lapsed { of })
        }),
{
    reveal(pathed);
    reveal(followed);
    let g = pathed(h, a, n, of, from, to);
    if of != ISet::<Addr>::empty() {
        let l = turned(a, n, Act::Lapsed { of });
        assert(l[n] == Act::Lapsed { of });
        assert forall|i: int| n < i < l.len() implies !is_silent(#[trigger] l[i]) by {
            assert(l[i] == a[i - 1]);
        }
        if from != to {
            let z = turned(l, n + 1, Act::Path { to });
            assert(z[n] == l[n] && z[n + 1] == Act::Path { to });
            assert forall|i: int| n + 1 < i < z.len() implies !is_silent(#[trigger] z[i]) by {
                assert(z[i] == l[i - 1]);
            }
        }
    } else {
        lemma_last_opened(a, n);
        let k = last_opened(a, n);
        if k > 0 && went(h, a, n, from) != to {
            assert forall|i: int| n <= i < g.len() implies #[trigger] g[i] == if i < k {
                a[i]
            } else if i == k {
                Act::Path { to }
            } else {
                a[i - 1]
            } by {}
            assert(g[k - 1] == a[k - 1]);
        }
    }
}

// =====================================================================================================================
// The timer
// =====================================================================================================================

/// What one unit goes by.
#[verifier::opaque]
pub open spec fn prove_facts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> bool {
    &&& lapse_facts(h, old, u, new, w, w2, fs)
    &&& paths_named(h, new, w2, whole_next(old, u, new, w, w2, fs))
    &&& paths_kept(new)
}

/// The timer's own unit, or one that left the connection as it was.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_timed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        trs_lawful(old.slots[c].q.h3s.conn) && trs_lawful(new.slots[c].q.h3s.conn),
        old.slots[c].q.h3s.conn.now <= u->Timer_now,
        old.slots[c].q.h3s.conn.paths.paths.has(road_id(old.slots[c].q)) && new.slots[c].q.h3s.conn.paths.paths.has(road_id(old.slots[c].q)),
    ensures
        new.slots[c].q == old.slots[c].q || paths_timed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(
            old,
            new,
            Some(e),
        ) && new.slots[e].addrs == old.slots[e].addrs;
    if e == c {
        lemma_paths_timed(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
    } else {
        assert(new.slots[c] == old.slots[c]);
    }
}

/// A path whose wait the timer gave up waited before, and does not now.
#[verifier::spinoff_prover]
proof fn lemma_gave_up(x: SpecConn, y: SpecConn, p: PathId, n: int)
    requires
        trs_lawful(x) && trs_lawful(y),
        tr_grew(tr(x.paths.paths, p), tr(y.paths.paths, p)),
        tr(x.paths.paths, p).len() <= n < tr(y.paths.paths, p).len(),
        forall|i: int| tr(x.paths.paths, p).len() <= i < tr(y.paths.paths, p).len() ==> (#[trigger] tr(y.paths.paths, p)[i]) is Expired,
        x.paths.paths.ever(p) ==> x.paths.paths.has(p),
        y.paths.paths.ever(p) ==> y.paths.paths.has(p),
    ensures
        x.paths.paths.has(p) && timed(x.paths.paths.path(p)) && !timed(y.paths.paths.path(p)),
{
    let (t, u) = (tr(x.paths.paths, p), tr(y.paths.paths, p));
    assert(run_may(u)) by {
        reveal(trs_lawful);
    }
    let k = t.len() as int;
    lemma_run_prefix(u, k);
    assert(u.take(k) =~= t);
    assert(u[k] is Expired);
    assert(val_run(t).challenge is Some && !val_run(t).owed);
    assert(t.len() > 0);
    assert(x.paths.paths.ever(p) && y.paths.paths.ever(p));
    lemma_as_path(x, p, (val_run(t).challenge->0).0);
    lemma_as_path(y, p, (val_run(t).challenge->0).0);
    lemma_run_prefix(u, u.len() - 1);
    assert(u.take(u.len() - 1) =~= u.drop_last());
    assert(u[u.len() - 1] is Expired);
    assert(val_run(u).challenge is None);
}

/// ... and one that waited, and does not now, has the event.
proof fn lemma_over_by(x: SpecConn, y: SpecConn, p: PathId)
    requires
        trs_lawful(x) && trs_lawful(y),
        tr_grew(tr(x.paths.paths, p), tr(y.paths.paths, p)),
        x.paths.paths.has(p) && y.paths.paths.has(p),
        timed(x.paths.paths.path(p)) && !timed(y.paths.paths.path(p)),
    ensures
        tr(x.paths.paths, p).len() < tr(y.paths.paths, p).len(),
{
    let (t, u) = (tr(x.paths.paths, p), tr(y.paths.paths, p));
    let d = arbitrary::<[u8; 8]>();
    lemma_as_path(x, p, d);
    lemma_as_path(y, p, d);
    if t.len() == u.len() {
        assert(t =~= u);
    }
}

/// The unit's `Lapsed` names the waits that the timer gave up.
#[verifier::spinoff_prover]
pub proof fn lemma_waits_over(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, f: Fed)
    requires
        unit_ok(old, u, new),
        slots_on_paths(old),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u matches Unit::Transmit { slot, .. } ==> slot != c,
        fed_told(h, f),
        f.x.rs is Some,
        f.x == old.slots[c].q.h3s.conn && f.y == new.slots[c].q.h3s.conn,
        f.m == old.slots[c].addrs && f.m2 == new.slots[c].addrs,
        f.of == lapses(old, u, new, c),
        all_held(f.x, f.m) && all_held(f.y, f.m2),
        f.m.dom() == conn_paths(f.x) && f.m2.dom() == conn_paths(f.y),
        f.m.contains_key(road_id(old.slots[c].q)),
        u is Timer ==> f.x.now <= u->Timer_now,
        f.of != ISet::<Addr>::empty() ==> 0 < f.b.len() < f.g.len() && f.g[f.b.len() as int] == (Act::Lapsed { of: f.of }),
    ensures
        waits_over(f),
{
    reveal(fed_told);
    let (p, q) = (f.x.paths.paths, f.y.paths.paths);
    lemma_conn_paths(f.x);
    lemma_conn_paths(f.y);
    assert(forall|i: PathId| f.m.dom().contains(i) == p.has(i) && f.m2.dom().contains(i) == q.has(i));
    assert(forall|i: PathId| tr_grew(#[trigger] tr(p, i), tr(q, i))) by {
        reveal(conn_fed);
    }
    if u is Timer {
        assert(f.m.dom().contains(road_id(old.slots[c].q)) && f.m2.contains_key(road_id(old.slots[c].q)));
        assert(f.m2.dom().contains(road_id(old.slots[c].q)));
        lemma_unit_timed(old, u, new, c);
        assert forall|i: PathId, n: int| tr(p, i).len() <= n < tr(q, i).len() implies (#[trigger] tr(q, i)[n]) is Expired by {
            reveal(paths_timed);
        }
        assert forall|i: PathId| #[trigger] gave_up(f, i) && two_known(f.m) implies f.m.contains_key(i) && f.of.contains(f.m[i]) by {
            let n = choose|n: int| tr(p, i).len() <= n < tr(q, i).len() && (#[trigger] tr(q, i)[n]) is Expired;
            lemma_gave_up(f.x, f.y, i, n);
            assert(unwaited(old, new, c, i));
        }
        assert forall|z: Addr| #[trigger] f.of.contains(z) implies exists|i: PathId| #[trigger] on_addr(f.m, i, z) && gave_up(f, i) by {
            let i = choose|i: PathId| #[trigger] unwaited(old, new, c, i) && f.m[i] == z;
            assert(f.m2.contains_key(i));
            lemma_over_by(f.x, f.y, i);
            assert(tr(q, i)[tr(p, i).len() as int] is Expired);
            assert(on_addr(f.m, i, z) && gave_up(f, i));
        }
    } else {
        lemma_lapses_none(old, u, new, c);
        lemma_unexpired(old, u, new, c);
        assert forall|i: PathId| !#[trigger] gave_up(f, i) by {
            reveal(quic::api_spec::path_left::unexpired);
        }
    }
    reveal(waits_over);
}

/// No other unit gives up a wait.
#[verifier::spinoff_prover]
proof fn lemma_unexpired(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        slots_on_paths(old),
        !(u is Timer),
        u matches Unit::Transmit { slot, .. } ==> slot != c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        unexpired(old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths),
{
    let (a, b) = (old.slots[c], new.slots[c]);
    if u is Transmit {
        assert(sent_ok(old, u->Transmit_slot, u->Transmit_now, new));
        crate::amps::lemma_same_still(old, new, c);
    } else if u is Pump {
        crate::home_unit::lemma_pumped_is(old, u, new);
        let (e, ev, prog) = pumped(old, u, new);
        if e == c {
            assert(quictls::api_spec::qs_view::stash_on_path(a.q)) by {
                reveal(slots_on_paths);
            }
            lemma_feds_pump(a.q, u->Pump_now, u->Pump_rnd, b.q, ev, prog);
        } else {
            crate::amps::lemma_same_still(old, new, c);
        }
    } else if let Unit::Datagram { d, from, now, rnd } = u {
        if route_spec(old.route, d) matches SpecRoute::Existing(e) && old.slots.contains_key(e) && delivered(old, e, d, from, now, rnd, new) {
            let e = route_spec(old.route, d)->Existing_0;
            if e == c {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(a, from, path, b) && #[trigger] receive_step(a.q, d, path, now, rnd, b.q, ev);
                lemma_feds_receive(a.q, d, path, now, rnd, b.q, ev);
                reveal(conn_fed);
            } else {
                crate::amps::lemma_same_still(old, new, c);
            }
        } else {
            lemma_unit_still(old, u, new, c);
        }
    } else {
        lemma_unit_still(old, u, new, c);
    }
}

// =====================================================================================================================
// The packets
// =====================================================================================================================

/// Only a 1-RTT packet that a life opened has an answer.
#[verifier::spinoff_prover]
pub proof fn lemma_answers_short(s: SpecServer, w: World, c: ConnId, g: Seq<Act>, n: int)
    requires
        heard_ok(s, w),
        w.who.contains_key(c),
        plains(g) == got_pkts(s.slots[c].q.log),
        0 <= n < g.len(),
        g[n] is Opened,
        !(g[n]->Opened_p.kind is OneRtt),
    ensures
        answerless(g[n]->Opened_p),
{
    let q = s.slots[c].q;
    let l = w.ls[w.who[c]];
    lemma_plains_take(g, n);
    lemma_plains_take(g, n + 1);
    let k = plains(g.take(n)).len() as int;
    assert(plains(g).take(k + 1)[k] == plains(g)[k]);
    assert(told_by(s.hist, s.cfg.chains, l, q.log)) by {
        reveal(heard_ok);
        assert(slot_told(s.hist, s.cfg, l, q));
    }
    reveal(told_by);
    let e = lemma_pkt_at(q.log, k);
    quictls::api_spec::qs_undone::lemma_log_answers(s.cfg.chains, l.tp, q.log, e);
}

/// Where the log has its packet `k`.
proof fn lemma_pkt_at(log: Seq<TlsCall>, k: int) -> (e: int)
    requires
        0 <= k < got_pkts(log).len(),
    ensures
        0 <= e < log.len(),
        log[e] matches TlsCall::Got { p, .. } && p == got_pkts(log)[k],
    decreases log.len(),
{
    let d = log.drop_last();
    if log.last() is Got && k == got_pkts(log).len() - 1 {
        log.len() - 1
    } else {
        let e = lemma_pkt_at(d, k);
        assert(d[e] == log[e]);
        e
    }
}

} // verus!
