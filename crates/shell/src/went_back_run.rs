//! `went_back` of every life of a run: a connection that gave up the validation of the path it is on leaves it at once for the one validated
//! last, or can use it (`all_back`; RFC 9000 §9.3.2; carryover mm-path-act).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, slot_amp, lemma_log_kinds, lemma_unit_still, unsent_from};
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
use crate::path_told::{lemma_new_acts, lemma_only_new, lemma_unit_ix, lemma_woven_quiet};
use crate::proved_fed::*;
use crate::proved_run::*;
use crate::proved_sent::*;
use crate::proved_step::lemma_fed_proved;
use crate::roads::*;
use crate::slot_paths::{addrs_apart, slot_on_paths, slots_on_paths};
use crate::sent_on::{lemma_tx_acts, tx_facts};
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use crate::sent_on::lemma_run_is;
use crate::went_back::*;
use crate::proved_unit::*;
use crate::wrote::leader;
use crate::waited_run::*;
use crate::answered::*;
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
use quic::api_spec::path_heard::{ahead, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_left::unexpired;
use quic::api_spec::path_run::*;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::{timed, usable};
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
// The statement
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// If act `n` of `f` follows the end of a wait and says where the connection is, it says so by the rule; if act `n` ends the wait for the
/// address the connection is on, such an act follows, or the connection can use the address.
#[verifier::opaque]
pub open spec fn back_on(h: Seq<Ev>, f: Seq<Act>, n: int) -> bool {
    &&& f[n] matches Act::Path { to } ==> n > 0 && f[n - 1] is Lapsed ==> path_back(h, f.take(n), to)
    &&& f[n] matches Act::Lapsed { of } ==> of.contains(on_path(h, f.take(n))) ==> (n + 1 < f.len() && f[n + 1] is Path) || usable_at(
        h,
        f.take(n + 1),
        on_path(h, f.take(n)),
    )
}

#[verifier::opaque]
pub open spec fn all_back(h: Seq<Ev>, f: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < f.len() ==> #[trigger] back_on(h, f, n)
}

#[verifier::spinoff_prover]
proof fn lemma_back_cut(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, n: int)
    requires
        b.is_prefix_of(g),
        0 <= n < b.len(),
        back_on(h, b, n),
    ensures
        back_on(h, g, n),
{
    hide(path_back);
    hide(usable_at);
    hide(on_path);
    lemma_cut(b, g, n);
    lemma_cut(b, g, n + 1);
    if n > 0 {
        lemma_cut(b, g, n - 1);
    }
    reveal(back_on);
}

/// More acts, which keep the rule.
proof fn lemma_back_more(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>)
    requires
        b.is_prefix_of(g),
        all_back(h, b),
        forall|n: int| b.len() <= n < g.len() ==> #[trigger] back_on(h, g, n),
    ensures
        all_back(h, g),
{
    reveal(all_back);
    assert forall|n: int| 0 <= n < g.len() implies #[trigger] back_on(h, g, n) by {
        if n < b.len() {
            assert(back_on(h, b, n));
            lemma_back_cut(h, b, g, n);
        }
    }
}

/// An act that is neither.
proof fn lemma_back_none(h: Seq<Ev>, f: Seq<Act>, n: int)
    requires
        !(f[n] is Lapsed),
        f[n] is Path ==> n > 0 && !(f[n - 1] is Lapsed),
    ensures
        back_on(h, f, n),
{
    reveal(back_on);
}

// =====================================================================================================================
// The timer's unit
// =====================================================================================================================

/// What the unit is to slot `c`.
pub open spec fn as_fed(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId) -> Fed {
    Fed {
        x: old.slots[c].q.h3s.conn,
        y: new.slots[c].q.h3s.conn,
        m: old.slots[c].addrs,
        m2: new.slots[c].addrs,
        b: fs[w.who[c]],
        g: whole_next(old, u, new, w, w2, fs)[w.who[c]],
        of: lapses(old, u, new, c),
        path: None,
        len: 0,
    }
}

/// The timer gave up a wait of slot `c`: the acts it put in.
#[verifier::spinoff_prover]
proof fn lemma_over_acts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        w2.who[c] == w.who[c],
        f == as_fed(old, u, new, w, w2, fs, c),
        f.x.v_phase_spec() is Open,
        f.of != ISet::<Addr>::empty(),
    ensures
        0 < f.b.len() < f.g.len() && f.b.is_prefix_of(f.g) && f.g[f.b.len() as int] == (Act::Lapsed { of: f.of }),
        forall|n: int| f.b.len() <= n < f.g.len() ==> !((#[trigger] f.g[n]) is Opened) && !(f.g[n] is Sent),
        forall|n: int| f.b.len() < n < f.g.len() ==> !((#[trigger] f.g[n]) is Lapsed),
        forall|n: int| 0 <= n < f.g.len() ==> !((#[trigger] f.g[n]) is Dropped),
{
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    lemma_fed_named(h, old, u, new, w, w2, fs, c, f);
    lemma_fed_paths(h, old, u, new, w, w2, fs, c, f);
    lemma_new_said(h, old, u, new, w, w2, fs, c);
    lemma_quiet_whole(h, old, u, new, w, w2, fs, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_kept_all(h, old, u, new, w, w2, fs, c);
    assert(u is Timer) by {
        if !(u is Timer) {
            lemma_lapses_none(old, u, new, c);
        }
    }
    assert(!hears(old, u, new, c)) by {
        reveal(hears);
    }
    reveal(new_said);
}

proof fn lemma_up_to(g: Seq<Act>, n: int)
    requires
        0 <= n < g.len(),
        g[n] is Lapsed,
        forall|i: int| n <= i < g.len() ==> !((#[trigger] g[i]) is Opened) && !(g[i] is Sent),
        forall|i: int| n < i < g.len() ==> !((#[trigger] g[i]) is Lapsed),
        forall|i: int| 0 <= i < g.len() ==> !((#[trigger] g[i]) is Dropped),
    ensures
        up_to(g, g.take(n + 1)),
{
    let t = g.take(n + 1);
    assert(g.take(t.len() as int) =~= t);
    assert(t.last() == g[n]);
    reveal(so_far);
}

/// What a slot's connection keeps.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_lawful(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
    ensures
        ({
            let (k, m) = (new.slots[c].q.h3s.conn, new.slots[c].addrs);
            trs_lawful(k) && all_held(k, m) && addrs_apart(m) && forall|p: PathId| #[trigger] m.contains_key(p) ==> k.paths.paths.has(p)
        }),
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_told_laws(h, old, u, new, w, w2, fs, c);
    lemma_held_all(new, c);
    let (k, m) = (new.slots[c].q.h3s.conn, new.slots[c].addrs);
    lemma_conn_paths(k);
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies k.paths.paths.has(p) by {
        assert(m.dom().contains(p));
    }
}

/// ... and the connection after them.
#[verifier::spinoff_prover]
proof fn lemma_over_with(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, new, w2, whole_next(old, u, new, w, w2, fs)),
        hears_on(u, new, w, w2, c),
        w2.who[c] == w.who[c],
        f == as_fed(old, u, new, w, w2, fs, c),
        f.x.v_phase_spec() is Open,
        f.of != ISet::<Addr>::empty(),
    ensures
        0 < f.b.len() < f.g.len() && f.b.is_prefix_of(f.g) && f.g[f.b.len() as int] == (Act::Lapsed { of: f.of }),
        forall|n: int| f.b.len() < n < f.g.len() ==> !((#[trigger] f.g[n]) is Lapsed),
        over_with(h, f.y, f.m2, f.g, f.g.take(f.b.len() as int + 1)),
        f.m.contains_key(road_id(old.slots[c].q)) && f.m2.contains_key(road_id(new.slots[c].q)),
        on_path(h, f.b) == f.m[road_id(old.slots[c].q)] && on_path(h, f.g) == f.m2[road_id(new.slots[c].q)],
{
    hide(lapses);
    hide(conn_proved);
    hide(on_path);
    lemma_over_acts(h, old, u, new, w, w2, fs, c, f);
    lemma_up_to(f.g, f.b.len() as int);
    lemma_fed_named(h, old, u, new, w, w2, fs, c, f);
    lemma_slot_lawful(h, old, u, new, w, w2, fs, c);
    assert(conn_proved(h, f.y, f.m2, f.g)) by {
        reveal(all_proved);
    }
    reveal(over_with);
    reveal(ends_named);
}

/// What the timer did to the path the connection was on.
#[verifier::spinoff_prover]
proof fn lemma_road_timed(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        f == as_fed(old, u, new, w, w2, fs, c),
        f.x.v_phase_spec() is Open,
        f.of != ISet::<Addr>::empty(),
        f.m.contains_key(road_id(old.slots[c].q)) && f.m2.contains_key(road_id(new.slots[c].q)),
    ensures
        f.m2 == f.m,
        ({
            let (p, q, k) = (road_id(old.slots[c].q), road_id(new.slots[c].q), f.y.paths.paths);
            &&& q != p ==> !usable(k.path(p)) && k.hist_spec().len() > 0 && k.hist_spec().last() == q && f.of.contains(f.m[p]) && f.m[q] != f.m[p]
            &&& q == p && f.of.contains(f.m[p]) ==> usable(k.path(q))
        }),
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    lemma_told_laws(h, old, u, new, w, w2, fs, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_held_all(old, c);
    lemma_held_all(new, c);
    assert(u is Timer) by {
        if !(u is Timer) {
            lemma_lapses_none(old, u, new, c);
        }
    }
    let (p, q) = (road_id(old.slots[c].q), road_id(new.slots[c].q));
    assert(exists|x: Addr| f.of.contains(x)) by {
        if !(exists|x: Addr| f.of.contains(x)) {
            assert(f.of =~= ISet::<Addr>::empty());
        }
    }
    let x = choose|x: Addr| f.of.contains(x);
    let z = choose|z: PathId| #[trigger] unwaited(old, new, c, z) && old.slots[c].addrs[z] == x;
    let ev = lemma_timer_of(old, u, new, c, z);
    lemma_conn_paths(f.x);
    lemma_conn_paths(f.y);
    assert(f.m.dom().contains(p) && f.m2.dom().contains(p));
    assert(old.slots[c].q.h3s.conn.now <= u->Timer_now) by {
        reveal(clocks_met);
    }
    assert(new.slots[c].q != old.slots[c].q);
    lemma_unit_timed(old, u, new, c);
    lemma_still_timeout(old.slots[c].q, u->Timer_now, u->Timer_rnd.conn, new.slots[c].q, ev);
    reveal(paths_timed);
    if q != p {
        assert(unwaited(old, new, c, p));
        assert(f.m.contains_key(q));
        assert(f.m[p] != f.m[q]);
    } else if f.of.contains(f.m[p]) {
        let v = choose|v: PathId| #[trigger] unwaited(old, new, c, v) && f.m[v] == f.m[p];
        assert(v == p);
    }
}

/// The two acts of the timer's.
#[verifier::spinoff_prover]
proof fn lemma_back_timer(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed, n: int)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, new, w2, whole_next(old, u, new, w, w2, fs)),
        hears_on(u, new, w, w2, c),
        w2.who[c] == w.who[c],
        f == as_fed(old, u, new, w, w2, fs, c),
        f.x.v_phase_spec() is Open,
        f.of != ISet::<Addr>::empty(),
        f.b.len() <= n < f.g.len(),
    ensures
        back_on(h, f.g, n),
{
    hide(lapses);
    hide(path_back);
    hide(usable_at);
    lemma_over_with(h, old, u, new, w, w2, fs, c, f);
    lemma_road_timed(h, old, u, new, w, w2, fs, c, f);
    let (b, g, i) = (f.b, f.g, f.b.len() as int);
    let (p, q) = (road_id(old.slots[c].q), road_id(new.slots[c].q));
    let t = g.take(i + 1);
    lemma_cut(b, g, i);
    assert(b.take(i) =~= b);
    assert(t.drop_last() =~= b && t.last() == g[i]);
    assert(on_path(h, t) == on_path(h, b));
    if n == i {
        if f.of.contains(f.m[p]) {
            if q == p {
                lemma_can_use(h, f.y, f.m2, g, t, q);
            } else {
                lemma_path_put(h, old, u, new, w, w2, fs, c, f);
            }
        }
        reveal(back_on);
    } else if g[n] is Path && g[n - 1] is Lapsed {
        assert(n == i + 1);
        lemma_path_put(h, old, u, new, w, w2, fs, c, f);
        lemma_back(h, f.y, f.m2, g, t, p, q);
        reveal(back_on);
    } else {
        lemma_back_none(h, g, n);
    }
}

/// `Path` stands right after `Lapsed` just if the connection moved.
#[verifier::spinoff_prover]
proof fn lemma_path_put(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        hears_on(u, new, w, w2, c),
        f == as_fed(old, u, new, w, w2, fs, c),
        f.of != ISet::<Addr>::empty(),
        f.b.len() > 0,
        f.m.contains_key(road_id(old.slots[c].q)) && f.m2.contains_key(road_id(new.slots[c].q)),
    ensures
        ({
            let (i, from, to) = (f.b.len() as int + 1, road(old, c), road(new, c));
            &&& from != to ==> i < f.g.len() && f.g[i] == (Act::Path { to })
            &&& i < f.g.len() && f.g[i] is Path ==> from != to
        }),
{
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    let a = unpathed(old, u, new, w, w2, fs, c);
    let k = f.b.len() as int;
    assert(on_road(old, new, c));
    reveal(pathed);
    let l = turned(a, k, Act::Lapsed { of: f.of });
    if k + 1 < l.len() {
        assert(l[k + 1] == a[k]);
        assert(!is_silent(a[k]));
    }
    if road(old, c) != road(new, c) {
        assert(turned(l, k + 1, Act::Path { to: road(new, c) })[k + 1] == Act::Path { to: road(new, c) });
    }
}

// =====================================================================================================================
// One unit, and the run
// =====================================================================================================================

/// Of a unit that gave up no wait of the slot.
#[verifier::spinoff_prover]
proof fn lemma_back_quiet(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, f: Fed, n: int)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        f == as_fed(old, u, new, w, w2, fs, c),
        f.x.v_phase_spec() is Open,
        f.of == ISet::<Addr>::empty(),
        f.b.len() <= n < f.g.len(),
    ensures
        back_on(h, f.g, n),
{
    hide(lapses);
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    assert(f.b.len() > 0 && f.m.contains_key(road_id(old.slots[c].q)) && f.m2.contains_key(road_id(new.slots[c].q))) by {
        reveal(paths_named);
    }
    if u is Transmit && u->Transmit_slot == c {
        lemma_tx_new(h, old, u, new, w, w2, fs, sends_of(old, u, new, w, w2, fs, Seq::empty()));
        assert(!(f.g[n] is Path) && !(f.g[n] is Lapsed));
    } else {
        lemma_fed_paths(h, old, u, new, w, w2, fs, c, f);
    }
    lemma_back_none(h, f.g, n);
}

/// The connection was open before.
pub proof fn lemma_was_open(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        w2.who[c] == w.who[c] && fs[w.who[c]].is_prefix_of(whole_next(old, u, new, w, w2, fs)[w.who[c]]),
{
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_new_said(h, old, u, new, w, w2, fs, c);
}

/// Each life, over one unit.
#[verifier::spinoff_prover]
proof fn lemma_back_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        prove_facts(h, old, u, new, w, w2, fs),
        all_proved(h, new, w2, whole_next(old, u, new, w, w2, fs)),
        0 <= j < w2.ls.len(),
        j < w.ls.len() ==> all_back(h, fs[j]),
    ensures
        all_back(h, whole_next(old, u, new, w, w2, fs)[j]),
{
    hide(lapses);
    let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
    let g = whole_next(old, u, new, w, w2, fs)[j];
    lemma_prove_basics(h, old, u, new, w, w2, fs);
    lemma_road_basics(h, old, u, new, w, w2, fs);
    let c = leader(w2, j);
    if led(w2, j) && new.slots[c].q.h3s.conn.v_phase_spec() is Open && w.who.contains_key(c) {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        lemma_was_open(h, old, u, new, w, w2, fs, c);
        let f = as_fed(old, u, new, w, w2, fs, c);
        assert forall|n: int| b.len() <= n < g.len() implies #[trigger] back_on(h, g, n) by {
            if lapses(old, u, new, c) == ISet::<Addr>::empty() {
                lemma_back_quiet(h, old, u, new, w, w2, fs, c, f, n);
            } else {
                if !(u is Timer) {
                    lemma_lapses_none(old, u, new, c);
                }
                lemma_back_timer(h, old, u, new, w, w2, fs, c, f, n);
            }
        }
    } else {
        lemma_unlapsed(h, old, u, new, w, w2, fs, j);
        assert forall|n: int| b.len() <= n < g.len() implies #[trigger] back_on(h, g, n) by {
            assert(!(g[n] is Lapsed) && !(g[n] is Path));
            lemma_back_none(h, g, n);
        }
    }
    assert(all_back(h, b)) by {
        reveal(all_back);
    }
    lemma_back_more(h, b, g);
}

#[verifier::spinoff_prover]
pub proof fn lemma_back_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        all_back(h, whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        if j < led_of(run, units, i).0.ls.len() {
            lemma_back_at(h, cfg, run, units, i, j);
        }
        lemma_prove_facts(h, cfg, run, units, i);
        lemma_all_proved(h, cfg, run, units, k);
        lemma_back_unit(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i), j);
    }
}

/// Of each whole life.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        all_back(h, whole(run, units, ls)[j].acts),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
    lemma_run_is(h, cfg, run, units);
    lemma_back_at(h, cfg, run, units, units.len() as int, j);
}

// =====================================================================================================================
// What `act_ok` asks of it
// =====================================================================================================================

/// No act but a `Path` comes where a connection is left stranded.
#[verifier::spinoff_prover]
pub proof fn lemma_not_stranded(h: Seq<Ev>, f: Seq<Act>, n: int)
    requires
        all_back(h, f),
        0 < n < f.len(),
        !(f[n] is Path),
    ensures
        !left_stranded(h, f.take(n)),
{
    let a = f.take(n);
    if left_stranded(h, a) {
        reveal(left_stranded);
        assert(a.drop_last() =~= f.take(n - 1));
        assert(a.last() == f[n - 1]);
        assert(on_path(h, a) == on_path(h, f.take(n - 1)));
        assert(back_on(h, f, n - 1)) by {
            reveal(all_back);
        }
        reveal(back_on);
    }
}

/// A `Path` after the end of a wait goes by the rule.
pub proof fn lemma_path_after(h: Seq<Ev>, f: Seq<Act>, n: int)
    requires
        all_back(h, f),
        0 < n < f.len(),
        f[n] is Path && f[n - 1] is Lapsed,
    ensures
        path_back(h, f.take(n), f[n]->Path_to),
{
    assert(back_on(h, f, n)) by {
        reveal(all_back);
    }
    reveal(back_on);
}

} // verus!
