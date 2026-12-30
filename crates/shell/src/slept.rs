//! `master::woken_by` of the server's own lives. A clock read is a unit whose step says how long the wait before it was allowed to be
//! (`settled::clocked_ok`); the connection was open then, or nothing it did later was an open connection's (`lemma_quiet_on`).
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::tp_rest;
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::homebody;
use crate::home_ack::*;
use crate::home_fired::{lemma_viewed, viewed};
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_tally::lemma_home_tally;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::lemma_shut_sends;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::wake::*;
use crate::why_run::{all_led, led_ok, lemma_counts, lemma_led_known, lemma_run_moved, lemma_rx_len, slots_moved};
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::slots;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::why_known::{lemma_known_step, one_call};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;

verus! {

// =====================================================================================================================
// The folds of a life with recovery's acts and of the same without them
// =====================================================================================================================

pub proof fn lemma_blind_idle(h: Seq<Ev>, a: Seq<Act>)
    requires
        starts(a),
    ensures
        last_active(h, a) == last_active(h, strip(a)),
        eliciting_since(a) == eliciting_since(strip(a)),
        packets_opened(a) == packets_opened(strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_blind_idle(h, b);
        lemma_blind(h, a);
        lemma_blind(h, b);
        lemma_strip_len(b);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(b));
            assert(strip(a).last() == blank(a.last()));
        }
    }
}

// =====================================================================================================================
// A connection that ended
// =====================================================================================================================

/// Life `j` has no open connection.
pub open spec fn shut_at(s: SpecServer, w: World, j: int) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j ==> !(s.slots[c].q.h3s.conn.v_phase_spec() is Open)
}

/// What a run says of one unit and the lives before and after it, for this file.
#[verifier::opaque]
pub open spec fn went_on(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& unit_at(h, old, u, new, w, w2)
    &&& acts_as(w2, acts_next(old, u, new, w))
    &&& heard_ok(old, w) && heard_ok(new, w2)
    &&& all_led(old, w) && all_led(new, w2)
    &&& slots_moved(cert_names(old.cfg), old, new)
}

pub proof fn lemma_went_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        went_on(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i + 1);
    lemma_led_known(h, cfg, run, units, i);
    lemma_led_known(h, cfg, run, units, i + 1);
    lemma_run_moved(h, cfg, run, units, i);
    reveal(led_next);
    reveal(went_on);
}

pub proof fn lemma_went_grows(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        went_on(h, old, u, new, w, w2),
    ensures
        grows(w.ls, w2.ls),
        who_kept(w, w2),
{
    reveal(went_on);
    reveal(unit_at);
}

pub proof fn lemma_went_worlds(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        went_on(h, old, u, new, w, w2),
    ensures
        world_ok(old, w),
        world_ok(new, w2),
{
    reveal(went_on);
    reveal(unit_at);
}

pub proof fn lemma_went_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        went_on(h, old, u, new, w, w2),
    ensures
        unit_ok(old, u, new),
        unit_turn(old, u),
        acts_as(w2, acts_next(old, u, new, w)),
        new.hist.is_prefix_of(h),
{
    reveal(went_on);
    reveal(unit_at);
}

/// A slot whose connection was not open: it is not open after the unit, and opened no packet in it.
#[verifier::spinoff_prover]
proof fn lemma_shut_slot(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        went_on(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        old.slots.contains_key(c) && new.slots.contains_key(c),
        w2.who[c] == w.who[c],
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        packets_opened(w.ls[w.who[c]].acts) == packets_opened(w2.ls[w.who[c]].acts),
{
    hide(conn_moved);
    reveal(went_on);
    let j = w.who[c];
    lemma_same_who(h, old, u, new, w, w2, c);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(conn_moved(cert_names(old.cfg), p, q));
    assert(led_ok(w.ls[j], p) && led_ok(w2.ls[j], q)) by {
        reveal(all_led);
    }
    assert(slot_told(old.hist, old.cfg, w.ls[j], p) && slot_told(new.hist, new.cfg, w2.ls[j], q)) by {
        reveal(heard_ok);
    }
    lemma_shut_step(cert_names(old.cfg), p, q);
    lemma_rx_len(old.hist, old.cfg, w.ls[j], p);
    lemma_rx_len(new.hist, new.cfg, w2.ls[j], q);
}

pub proof fn lemma_shut_step(names: Seq<Seq<u8>>, p: SpecQuicServer, q: SpecQuicServer)
    requires
        conn_moved(names, p, q),
        quictls::why_known::why_told(p),
        !(p.h3s.conn.v_phase_spec() is Open),
    ensures
        !(q.h3s.conn.v_phase_spec() is Open),
        q.h3s.conn.rx_log == p.h3s.conn.rx_log,
{
    if p != q {
        assert(one_call(p, q));
        lemma_known_step(p, q);
    }
}

/// A datagram that the life of such a slot sent in the unit.
#[verifier::spinoff_prover]
proof fn lemma_shut_sent(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, v: int)
    requires
        went_on(h, old, u, new, w, w2),
        0 <= j < w.ls.len(),
        shut_at(old, w, j),
        w.ls[j].acts.len() <= v < w2.ls[j].acts.len(),
        w2.ls[j].acts[v] is Sent,
    ensures
        only_closes(w2.ls[j].acts[v]->Sent_ps),
{
    lemma_went_grows(h, old, u, new, w, w2);
    assert(sends_new(old, new, w, w2) && unit_ok(old, u, new) && (u is Transmit || logs_same(old, new))) by {
        reveal(went_on);
        reveal(unit_at);
    }
    let x = w2.ls[j].acts[v];
    let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(old, new, d, m, x->Sent_at, x->Sent_ps) && w2.who.contains_key(d) && w2.who[d] == j;
    assert(w.who.contains_key(d) && w.who[d] == j);
    lemma_shut_slot(h, old, u, new, w, w2, d);
    lemma_shut_logged(old, u, new, d, m, x->Sent_at, x->Sent_ps);
}

/// One unit: what such a life does in it is no open connection's, and it has none after.
#[verifier::spinoff_prover]
proof fn lemma_shut_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        went_on(h, old, u, new, w, w2),
        0 <= j < w.ls.len(),
        shut_at(old, w, j),
    ensures
        shut_at(new, w2, j),
        w.ls[j].acts.is_prefix_of(w2.ls[j].acts),
        forall|v: int| w.ls[j].acts.len() <= v < w2.ls[j].acts.len() ==> !live_act(#[trigger] w2.ls[j].acts[v]),
{
    lemma_went_grows(h, old, u, new, w, w2);
    assert(life_grows(w.ls[j], w2.ls[j]));
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j implies !(new.slots[c].q.h3s.conn.v_phase_spec() is Open)
        && packets_opened(b) == packets_opened(a) by {
        assert(w.who.contains_key(c) && w.who[c] == j);
        lemma_shut_slot(h, old, u, new, w, w2, c);
    }
    if !led(w2, j) {
        lemma_dropped_acts(h, old, u, new, w, w2, j);
    } else {
        let c = leader(w2, j);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(b.take(a.len() as int) =~= a);
        assert forall|v: int| a.len() <= v < b.len() implies !live_act(#[trigger] b[v]) by {
            if b[v] is Opened {
                lemma_counts(b, v);
                lemma_counts(b.take(v), a.len() as int);
                assert(b.take(v).take(a.len() as int) =~= a);
            }
            if b[v] is Sent {
                lemma_shut_sent(h, old, u, new, w, w2, j, v);
            }
        }
    }
}

/// A datagram that a connection not open logged in a unit.
#[verifier::spinoff_prover]
proof fn lemma_shut_logged(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, m: int, at: int, ps: Seq<quic::datagram::SpecOutPacket>)
    requires
        unit_ok(old, u, new),
        u is Transmit || logs_same(old, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        logged_since(old, new, c, m, at, ps),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        only_closes(ps),
{
    if u is Transmit {
        let slot = u->Transmit_slot;
        if slot == c {
            lemma_shut_sends(old, c, u->Transmit_now, new, m);
        } else {
            assert(new.slots[c] == old.slots[c]);
        }
    }
}

/// HTTP/3 reads and answers for a life that a slot leads alone.
proof fn lemma_unled_said(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        0 <= j < moved_next(old, u, new, w).ls.len(),
        !led(acts_next(old, u, new, w), j),
    ensures
        acts_next(old, u, new, w).who == moved_next(old, u, new, w).who,
        acts_next(old, u, new, w).ls.len() == moved_next(old, u, new, w).ls.len(),
        acts_next(old, u, new, w).ls[j].acts == moved_next(old, u, new, w).ls[j].acts,
{
    reveal(acts_next);
    let v = moved_next(old, u, new, w);
    assert(led(v, j) ==> led(acts_next(old, u, new, w), j)) by {
        if led(v, j) {
            let c = leader(v, j);
            assert(acts_next(old, u, new, w).who.contains_key(c));
        }
    }
}

/// Only the unit that drops a slot takes it from its life.
proof fn lemma_moved_dropped(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, c: ConnId)
    requires
        0 <= j < w.ls.len(),
        w.who.contains_key(c) && w.who[c] == j,
        !moved_next(old, u, new, w).who.contains_key(c),
    ensures
        moved_next(old, u, new, w).ls[j].acts == w.ls[j].acts.push(Act::Gone { at: old.hist.len() as int }),
{
    reveal(moved_next);
    let x = Act::Gone { at: old.hist.len() as int };
    assert(w.ls[j].acts + seq![x] =~= w.ls[j].acts.push(x));
}

/// A life that is over does nothing more.
pub proof fn lemma_over_still(s: SpecServer, l: Life, m: Life)
    requires
        life_grows(l, m),
        l.acts.len() > 0,
        over(l),
        ticks_ok(s.hist, m),
    ensures
        m.acts == l.acts,
{
    let (a, b) = (l.acts, m.acts);
    assert(b.take(a.len() as int)[a.len() - 1] == b[a.len() - 1]);
    if b.len() > a.len() {
        assert(!(m.acts[a.len() - 1] is Gone));
    }
    assert(b =~= a);
}

/// A life that lost its slot in the unit, or had none, gained at most its end.
#[verifier::spinoff_prover]
pub proof fn lemma_dropped_acts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        went_on(h, old, u, new, w, w2),
        0 <= j < w.ls.len(),
        !led(w2, j),
    ensures
        w2.ls[j].acts == w.ls[j].acts || w2.ls[j].acts == w.ls[j].acts.push(Act::Gone { at: old.hist.len() as int }),
{
    lemma_went_grows(h, old, u, new, w, w2);
    if !led(w, j) {
        lemma_went_worlds(h, old, u, new, w, w2);
        assert(ticks_ok(old.hist, w.ls[j]) && ticks_ok(new.hist, w2.ls[j]) && over(w.ls[j]));
        lemma_over_still(new, w.ls[j], w2.ls[j]);
    } else {
        lemma_went_unit(h, old, u, new, w, w2);
        let v = moved_next(old, u, new, w);
        crate::h3_told::lemma_moved(old, u, new, w);
        assert(!led(acts_next(old, u, new, w), j)) by {
            if led(acts_next(old, u, new, w), j) {
                let c = leader(acts_next(old, u, new, w), j);
                assert(w2.who.contains_key(c) && w2.who[c] == j);
            }
        }
        lemma_unled_said(old, u, new, w, j);
        let c = leader(w, j);
        assert(w.who.contains_key(c) && w.who[c] == j);
        if v.who.contains_key(c) {
            assert(w2.who.contains_key(c) && w2.who[c] == w.who[c]);
        }
        lemma_moved_dropped(old, u, new, w, j, c);
    }
}

/// Of a life without an open connection at view `k`, no later act is an open connection's.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        shut_at(run[k], led_of(run, units, k).0, j),
    ensures
        j < led_of(run, units, m).0.ls.len(),
        shut_at(run[m], led_of(run, units, m).0, j),
        led_of(run, units, k).0.ls[j].acts.is_prefix_of(led_of(run, units, m).0.ls[j].acts),
        forall|v: int| led_of(run, units, k).0.ls[j].acts.len() <= v < led_of(run, units, m).0.ls[j].acts.len() ==> !live_act(
            #[trigger] led_of(run, units, m).0.ls[j].acts[v]),
    decreases m - k,
{
    hide(server_ok_run);
    let a = led_of(run, units, k).0.ls[j].acts;
    if m == k {
        assert(a.take(a.len() as int) =~= a);
    } else {
        lemma_quiet_on(h, cfg, run, units, k, m - 1, j);
        let (w, w2) = (led_of(run, units, m - 1).0, led_of(run, units, m).0);
        lemma_went_on(h, cfg, run, units, m - 1);
        lemma_shut_unit(h, run[m - 1], units[m - 1], run[m], w, w2, j);
        lemma_went_grows(h, run[m - 1], units[m - 1], run[m], w, w2);
        let (b, c) = (led_of(run, units, m - 1).0.ls[j].acts, led_of(run, units, m).0.ls[j].acts);
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|v: int| a.len() <= v < c.len() implies !live_act(#[trigger] c[v]) by {
            if v < b.len() {
                assert(c[v] == b[v]);
            }
        }
    }
}

// =====================================================================================================================
// The unit of a clock read
// =====================================================================================================================

/// `h[at]` is the clock read of unit `k`, before which life `j` had done `a` and had a slot.
pub open spec fn read_in(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, a: Seq<Act>, at: int) -> bool {
    &&& 0 <= k < units.len()
    &&& units[k] == (Unit::Observe { e: h[at] }) && h[at] is Clock
    &&& run[k].hist.len() == at
    &&& 0 <= j < led_of(run, units, k).0.ls.len()
    &&& led(led_of(run, units, k).0, j)
    &&& whole_of(run, units, k)[j] == a
}

proof fn lemma_sent_none(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, n: int)
    requires
        u is Transmit,
        0 <= j < w.ls.len(),
        w.ls[j].acts.len() <= n < acts_next(old, u, new, w).ls[j].acts.len(),
    ensures
        acts_next(old, u, new, w).ls[j].acts[n] is Sent,
{
    reveal(acts_next);
    reveal(moved_next);
}

/// Any other unit has no `Tick`.
#[verifier::spinoff_prover]
proof fn lemma_tick_none(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, n: int)
    requires
        went_on(h, old, u, new, w, w2),
        !(u is Observe && u->e is Clock),
        0 <= j < w.ls.len(),
        w.ls[j].acts.len() <= n < w2.ls[j].acts.len(),
    ensures
        !(w2.ls[j].acts[n] is Tick),
{
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    lemma_went_grows(h, old, u, new, w, w2);
    if !led(w2, j) {
        lemma_dropped_acts(h, old, u, new, w, w2, j);
        return;
    }
    let c = leader(w2, j);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    assert(w.who.contains_key(c) && w.who[c] == j);
    lemma_went_unit(h, old, u, new, w, w2);
    if u is Transmit {
        lemma_sent_none(old, u, new, w, j, n);
    } else {
        assert(unit_at(h, old, u, new, w, w2)) by {
            reveal(went_on);
        }
        crate::idled::lemma_unit_unmoved(h, old, u, new, w, w2, c);
        assert(b[n] == b.skip(a.len() as int)[n - a.len()]);
    }
}

pub proof fn lemma_moved_born(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        moved_next(old, u, new, w).ls.len() > w.ls.len(),
    ensures
        u is Datagram,
        moved_next(old, u, new, w).ls.len() == w.ls.len() + 1,
        moved_next(old, u, new, w).who == w.who.insert(new_slot(old, new), w.ls.len() as int),
{
    reveal(moved_next);
}

/// A life begins with no `Tick`.
#[verifier::spinoff_prover]
proof fn lemma_tick_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, n: int)
    requires
        went_on(h, old, u, new, w, w2),
        w.ls.len() <= j < w2.ls.len(),
        0 <= n < w2.ls[j].acts.len(),
    ensures
        !(w2.ls[j].acts[n] is Tick),
        !(u is Observe),
{
    lemma_went_grows(h, old, u, new, w, w2);
    lemma_went_unit(h, old, u, new, w, w2);
    crate::h3_told::lemma_moved(old, u, new, w);
    lemma_moved_born(old, u, new, w);
    let c = new_slot(old, new);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    assert(!w.who.contains_key(c)) by {
        lemma_went_worlds(h, old, u, new, w, w2);
        reveal(world_ok);
        if w.who.contains_key(c) {
            assert(w2.who[c] == w.who[c]);
        }
    }
    assert(sends_new(old, new, w, w2) && unit_at(h, old, u, new, w, w2)) by {
        reveal(went_on);
        reveal(unit_at);
    }
    assert(born(w2.ls[j]) == old.hist.len());
    lemma_unit_new(h, old, u, new, w, w2, c);
    lemma_born_hist(old, u, new, c);
    assert(ticks_ok(new.hist, w2.ls[j])) by {
        lemma_went_worlds(h, old, u, new, w, w2);
        reveal(world_ok);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_born_hist(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        new.hist.len() == old.hist.len() + 1,
{
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    assert(dispatch_ok(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new));
}

/// A `Tick` that a life gained in the unit is of the clock read the unit is.
#[verifier::spinoff_prover]
pub proof fn lemma_tick_new(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, n: int, at: int)
    requires
        went_on(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }) <= n < w2.ls[j].acts.len(),
        w2.ls[j].acts[n] == (Act::Tick { at }),
    ensures
        u == (Unit::Observe { e: h[at] }) && h[at] is Clock,
        old.hist.len() == at,
        j < w.ls.len() && led(w, j),
        w2.ls[j].acts == w.ls[j].acts.push(Act::Tick { at }),
        w2.who == w.who,
{
    if j >= w.ls.len() {
        lemma_tick_born(h, old, u, new, w, w2, j, n);
    }
    if !(u is Observe && u->e is Clock) {
        lemma_tick_none(h, old, u, new, w, w2, j, n);
    }
    lemma_went_unit(h, old, u, new, w, w2);
    lemma_quiet_now(old, u, new);
    let a = w.ls[j].acts;
    let x = Act::Tick { at: old.hist.len() as int };
    assert(w2.who == w.who && w2.ls[j].acts == if over(w.ls[j]) { a } else { a + seq![x] }) by {
        reveal(acts_next);
        reveal(moved_next);
    }
    assert(a + seq![x] =~= a.push(x));
    assert(led(w, j)) by {
        lemma_went_worlds(h, old, u, new, w, w2);
    }
    assert(new.hist[at] == h[at]);
}

/// No step of recovery is left after its last.
proof fn lemma_woven_tick(r: LdRun, addrs: Map<PathId, Addr>, b: Seq<Act>, at: int)
    requires
        b.len() > 0,
    ensures
        woven(r, addrs, false, r.steps.len() as int, b, seq![Act::Tick { at }]) == b.push(Act::Tick { at }),
{
    let (o, xs) = (r.steps.len() as int, seq![Act::Tick { at }]);
    assert(stop(r, false, o, xs, 0) == o && stop(r, false, o, xs, 1) == o);
    let none = run_acts(r, addrs, o, o);
    assert(none =~= Seq::<Act>::empty());
    reveal_with_fuel(weave, 3);
    assert(b + none =~= b);
    assert(b.push(xs[0]) + none =~= b.push(xs[0]));
}

/// The whole life, one clock read on.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_tick(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Observe && units[i]->e is Clock,
        0 <= j < led_of(run, units, i).0.ls.len(),
        led(led_of(run, units, i).0, j),
        led_of(run, units, i + 1).0.who == led_of(run, units, i).0.who,
        led_of(run, units, i + 1).0.ls[j].acts == led_of(run, units, i).0.ls[j].acts.push(Act::Tick { at }),
    ensures
        whole_of(run, units, i + 1)[j] == whole_of(run, units, i)[j].push(Act::Tick { at }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_went_on(h, cfg, run, units, i);
    lemma_went_grows(h, old, u, new, w, w2);
    lemma_went_worlds(h, old, u, new, w, w2);
    lemma_went_unit(h, old, u, new, w, w2);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_quiet_now(old, u, new);
    let c = leader(w2, j);
    assert(led(w2, j)) by {
        let d = leader(w, j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
    }
    assert(w2.who.contains_key(c) && w2.who[c] == j && w.who.contains_key(c));
    assert(w.who.dom().contains(c) && old.slots.dom().contains(c));
    let b = fs[j];
    assert(b.len() > 0) by {
        reveal(wholes);
        assert(ticks_ok(old.hist, w.ls[j]));
        assert(strip(b) == strip(w.ls[j].acts));
        lemma_strip_len(w.ls[j].acts);
        lemma_strip_len(b);
    }
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(xs =~= seq![Act::Tick { at }]);
    let q = new.slots[c].q.h3s.conn;
    lemma_woven_tick(q.ld, new.slots[c].addrs, b, at);
    crate::pathed::lemma_pathed_still(new.hist, b.push(Act::Tick { at }), b.len() as int, crate::pathed::road(old, c), crate::pathed::road(new, c));
    reveal(whole_next);
    if !(q.v_phase_spec() is Open) {
        reveal_with_fuel(put_all, 2);
        assert(xs.drop_last() =~= Seq::<Act>::empty());
    }
}

/// Every clock read of a whole life has its unit.
#[verifier::spinoff_prover]
pub proof fn lemma_read_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int, i: int, at: int) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= i < whole_of(run, units, m)[j].len(),
        whole_of(run, units, m)[j][i] == (Act::Tick { at }),
    ensures
        k < m,
        read_in(h, run, units, k, j, whole_of(run, units, m)[j].take(i), at),
    decreases m,
{
    hide(server_ok_run);
    let e = m - 1;
    let (w, w2) = (led_of(run, units, e).0, led_of(run, units, m).0);
    let (fs, gs) = (whole_of(run, units, e), whole_of(run, units, m));
    if m == 0 {
        assert(false);
    }
    lemma_went_on(h, cfg, run, units, e);
    lemma_went_grows(h, run[e], units[e], run[m], w, w2);
    lemma_wholes_upto(h, cfg, run, units, e, m);
    lemma_wholes_upto(h, cfg, run, units, e, e);
    let g = gs[j];
    assert(strip(g) == strip(w2.ls[j].acts) && starts(g)) by {
        reveal(wholes);
    }
    let n0 = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    let f = if j < w.ls.len() { fs[j] } else { Seq::empty() };
    assert(f.is_prefix_of(g) && strip(f) == strip(w2.ls[j].acts.take(n0))) by {
        reveal(wholes);
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(w2.ls[j].acts.take(n0) =~= w.ls[j].acts);
        } else {
            assert(w2.ls[j].acts.take(0) =~= Seq::<Act>::empty());
            assert(g.take(0) =~= f);
        }
    }
    if i < f.len() {
        assert(f[i] == g[i]);
        assert(f.take(i) =~= g.take(i));
        lemma_read_unit(h, cfg, run, units, e, j, i, at)
    } else {
        let b = w2.ls[j].acts;
        let n = lemma_place(b, g, i);
        assert(b[n] == g[i]);
        assert(n0 <= n) by {
            assert(g.take(f.len() as int) =~= f);
            lemma_strip_take(g, f.len() as int, i);
            if n < n0 {
                lemma_strip_take(b, n, n0);
            }
        }
        lemma_tick_new(h, run[e], units[e], run[m], w, w2, j, n, at);
        lemma_whole_tick(h, cfg, run, units, e, j, at);
        assert(g == f.push(Act::Tick { at }));
        assert(g.take(i) =~= f);
        e
    }
}

// =====================================================================================================================
// What the slot had
// =====================================================================================================================

/// Each slot began when its life did.
#[verifier::opaque]
pub open spec fn started_at(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> w.ls[w.who[c]].acts.len() > 0 && s.slots[c].started == time_of(
        h, w.ls[w.who[c]].acts.take(1))
}

#[verifier::spinoff_prover]
proof fn lemma_started_on(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        went_on(h, old, u, new, w, w2),
        started_at(h, old, w),
        w2.who.contains_key(c),
    ensures
        w2.ls[w2.who[c]].acts.len() > 0,
        new.slots[c].started == time_of(h, w2.ls[w2.who[c]].acts.take(1)),
{
    lemma_went_grows(h, old, u, new, w, w2);
    lemma_went_unit(h, old, u, new, w, w2);
    assert(unit_at(h, old, u, new, w, w2)) by {
        reveal(went_on);
    }
    let j = w2.who[c];
    let b = w2.ls[j].acts;
    if w.who.contains_key(c) {
        lemma_same_who(h, old, u, new, w, w2, c);
        let a = w.ls[j].acts;
        assert(life_grows(w.ls[j], w2.ls[j]));
        assert(a.len() > 0 && old.slots[c].started == time_of(h, a.take(1))) by {
            reveal(started_at);
        }
        assert(b.take(1) =~= a.take(1)) by {
            assert(b[0] == b.take(a.len() as int)[0]);
        }
        crate::compose::lemma_started_kept(old, u, new, c);
    } else {
        lemma_unit_new(h, old, u, new, w, w2, c);
        assert(begun_as(old, w2.ls[j])) by {
            reveal(unit_at);
        }
        assert(b[0] is Opened || b[0] is Refused) by {
            lemma_went_worlds(h, old, u, new, w, w2);
            assert(ticks_ok(new.hist, w2.ls[j]));
        }
        lemma_started_new(h, old, u, new, c, b);
    }
}

pub proof fn lemma_started(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        started_at(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k).0;
    if k == 0 {
        assert(w2.who =~= Map::<ConnId, int>::empty());
        reveal(started_at);
    } else {
        let i = k - 1;
        lemma_started(h, cfg, run, units, i);
        lemma_went_on(h, cfg, run, units, i);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies w2.ls[w2.who[c]].acts.len() > 0 && run[k].slots[c].started == time_of(
            h, w2.ls[w2.who[c]].acts.take(1)) by {
            lemma_started_on(h, run[i], units[i], run[k], led_of(run, units, i).0, w2, c);
        }
        reveal(started_at);
    }
}

/// A slot's first act is of the datagram that made it, which came at the time it began.
#[verifier::spinoff_prover]
proof fn lemma_started_new(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>)
    requires
        unit_ok(old, u, new) && unit_turn(old, u),
        new.hist.is_prefix_of(h),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        b.len() > 0,
        b[0] is Opened || b[0] is Refused,
        (match b[0] { Act::Opened { at, .. } | Act::Refused { at, .. } => at, _ => 0 }) == old.hist.len(),
    ensures
        new.slots[c].started == time_of(h, b.take(1)),
{
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    assert(new.slots[c].started == old.last_now) by {
        assert(dispatch_ok(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new));
    }
    assert(new.hist[old.hist.len() as int] == h[old.hist.len() as int]);
    let one = b.take(1);
    assert(one.drop_last() =~= Seq::<Act>::empty());
    assert(one.last() == b[0]);
}

// =====================================================================================================================
// The two deadlines
// =====================================================================================================================

pub proof fn lemma_shl_pow(v: u64, n: nat)
    ensures
        quic::recovery::sat_shl(v, n) <= v * pow2(n),
    decreases n,
{
    if n == 0 {
        assert(pow2(0) == 1) by {
            lemma2_to64();
        }
        assert(quic::recovery::sat_shl(v, 0) == v);
        assert(v * 1 == v);
    } else {
        let m = (n - 1) as nat;
        lemma_shl_pow(v, m);
        lemma_pow2_unfold(n);
        assert(pow2(n) == 2 * pow2(m));
        assert(v * (2 * pow2(m)) == 2 * (v * pow2(m))) by (nonlinear_arith);
        assert(quic::recovery::sat_shl(v, n) == quic::recovery::sat_add(quic::recovery::sat_shl(v, m), quic::recovery::sat_shl(v, m)));
    }
}

/// The longest PTO of a connection whose paths are all path 0.
proof fn lemma_pto_one(v: quic::api_spec::conn_api::SpecRecovery, ids: Seq<PathId>, mad: u64)
    requires
        forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] == 0,
    ensures
        quic::conn::pto_max(v, ids, mad) <= rtt_base(v.rtt[0], mad, PacketKind::OneRtt),
    decreases ids.len(),
{
    reveal_with_fuel(quic::conn::pto_max, 2);
    if ids.len() > 0 {
        assert forall|i: int| 0 <= i < ids.drop_last().len() implies #[trigger] ids.drop_last()[i] == 0 by {
            assert(ids.drop_last()[i] == ids[i]);
        }
        lemma_pto_one(v, ids.drop_last(), mad);
        assert(ids[ids.len() - 1] == 0);
        assert(ids.last() == 0);
        assert(quic::conn::pto_max(v, ids, mad) == {
            let (a, b) = (quic::conn::pto_max(v, ids.drop_last(), mad), rtt_base(v.rtt[0], mad, PacketKind::OneRtt));
            if a < b { b } else { a }
        });
    }
}

/// What an open connection's own invariants say of its transport parameters and of its handshake.
pub proof fn lemma_sound_told(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        quictls::api_spec::qs_view::tp_told(q.h3s.conn, q.tls),
        q.tls.wire.peer_tp is Some ==> q.h3s.conn.hs.peer_tp is Some,
        q.h3s.conn.v_live(PacketKind::OneRtt) == (q.tls.hs.phase is Complete),
{
    hide(quic::tp::rfc_transport_params);
    reveal(crate::dropped::slot_sound);
    if q.tls.wire.peer_tp is Some {
        lemma_params_secrets(q.tls.cfg, q.tls.tp, q.tls.wire);
    }
}

/// The client's parameters go on TLS's record with the handshake secrets.
proof fn lemma_params_secrets(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, w: tls::rfc8446::SpecHsWire)
    requires
        tls::rfc8446::rfc8446_server(cfg, tp, w),
        w.peer_tp is Some,
    ensures
        w.hs is Some,
{
    reveal(tls::rfc8446::rfc8446_server);
    reveal(tls::rfc8446::rfc_flight_sent);
}

/// Our own transport parameters are the configuration's, but for the IDs.
pub proof fn lemma_ours(h: Seq<Ev>, cfg: SpecConfig, q: SpecQuicServer)
    requires
        quictls::api_spec::qs_view::tp_told(q.h3s.conn, q.tls),
        exists|od: Seq<u8>, at: int| #[trigger] crate::tp_ids::ids_told(h, cfg, q.tls.tp, od, at),
    ensures
        tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@),
{
    hide(quic::tp::rfc_transport_params);
    reveal(crate::tp_ids::ids_told);
}

/// The client's idle timeout and max_ack_delay that the connection goes by are those TLS was told.
pub proof fn lemma_theirs(q: SpecQuicServer)
    requires
        quictls::api_spec::qs_view::tp_told(q.h3s.conn, q.tls),
        q.tls.wire.peer_tp is Some ==> q.h3s.conn.hs.peer_tp is Some,
        quictls::api_spec::qs_tls::params_ok(q.log, q.tls),
    ensures
        (match q.h3s.conn.hs.peer_tp { Some(t) => t@.max_idle_timeout, None => 0 }) == their_tp(answers(q.log)).max_idle_timeout,
        q.h3s.conn.v_peer_mad_spec() == their_mad(answers(q.log)),
{
    hide(quic::tp::rfc_transport_params);
    let ev = answers(q.log);
    crate::credit::lemma_params_same(ev);
    lemma_unfold_v_peer_mad_spec(q.h3s.conn);
    if let Some(b) = peer_params(ev) {
        quic::tp::theorem_peer_tp_wf(b);
        let m = their_tp(ev).max_ack_delay;
        assert(1u64 << 14 == 16384) by (bit_vector);
        assert(m < 16384);
        assert(quic::lifecycle::spec_ms_to_us(m) == (m * 1000) as u64);
    }
}

/// All of it, by the acts `a` of its life.
pub(crate) proof fn lemma_tps(h: Seq<Ev>, cfg: SpecConfig, q: SpecQuicServer, s: Seq<Ev>, scfg: SpecConfig, m: Life)
    requires
        crate::dropped::slot_sound(q),
        slot_told(s, scfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        exists|od: Seq<u8>, at: int| #[trigger] crate::tp_ids::ids_told(h, cfg, q.tls.tp, od, at),
    ensures
        tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@),
        (match q.h3s.conn.hs.peer_tp { Some(t) => t@.max_idle_timeout, None => 0 }) == their_tp(answers(q.log)).max_idle_timeout,
        q.h3s.conn.v_peer_mad_spec() == their_mad(answers(q.log)),
{
    hide(quictls::api_spec::qs_view::tp_told);
    lemma_sound_told(q);
    lemma_ours(h, cfg, q);
    assert(quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    lemma_theirs(q);
}

/// The connection `q` counts its idle time by the parameters that the life's acts `a` tell.
#[verifier::opaque]
pub open spec fn tps_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    let ev = tls(h, cfg, l, a).1;
    &&& tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@)
    &&& (match q.h3s.conn.hs.peer_tp { Some(t) => t@.max_idle_timeout, None => 0 }) == their_tp(ev).max_idle_timeout
    &&& q.h3s.conn.v_peer_mad_spec() == their_mad(ev)
}

/// ... from the times they tell.
#[verifier::opaque]
pub open spec fn times_seen(h: Seq<Ev>, a: Seq<Act>, s: SpecSlot) -> bool {
    &&& s.q.h3s.conn.lc.idle.last == last_active(h, a)
    &&& s.started == time_of(h, a.take(1))
}

/// ... and its loss recovery, to a client at `x`.
#[verifier::opaque]
pub open spec fn counts_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot, now: u64, x: Addr) -> bool {
    &&& viewed(h, cfg, l, s, a, now, x)
    &&& current_path(h, cfg, l, a) == x
    &&& pto_count(h, cfg, l, a) == s.q.h3s.conn.ld.now_state().v.pto_count
}

/// The probe timeout of such a slot: the acts' for the one path it holds.
proof fn lemma_slot_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, x: Addr)
    requires
        crate::settled::owes_none(s.q),
        counts_seen(h, cfg, l, a, s, now, x),
        crate::slot_paths::slot_on_paths(s),
        s.q.h3s.conn.v_phase_spec() is Open,
    ensures
        s.q.h3s.conn.v_pto_spec() <= rtt_base(rtt(h, cfg, l, a, x), s.q.h3s.conn.v_peer_mad_spec(), PacketKind::OneRtt),
{
    reveal(counts_seen);
    let k = s.q.h3s.conn;
    let v = k.ld.now_state().v;
    assert(k.rs == Some(v)) by {
        reveal(crate::settled::owes_none);
    }
    assert(v.rtt[0] == rtt(h, cfg, l, a, x)) by {
        reveal(home_slot);
        reveal(crate::home::sync);
    }
    lemma_unfold_v_pto_spec(k);
    let ids = slots(k.paths.paths.ids());
    assert forall|i: int| 0 <= i < ids.len() implies #[trigger] ids[i] == 0 by {
        let p = k.paths.paths.ids()[i];
        assert(k.paths.paths.ids().contains(p));
        quic::api_spec::conn_paths::lemma_conn_paths(k);
        assert(s.addrs.dom().contains(p));
        reveal(home_slot);
        assert(p == 0);
    }
    lemma_pto_one(v, ids, k.v_peer_mad_spec());
}

/// All of it, of slot `c` of the view `s` that a wait until `until` began in.
#[verifier::opaque]
pub open spec fn wait_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, c: ConnId, a: Seq<Act>, until: Option<u64>, x: Addr) -> bool {
    &&& crate::settled::slot_waited(s, c, until)
    &&& s.slots.contains_key(c)
    &&& counts_seen(h, cfg, l, a, s.slots[c], s.last_now, x)
    &&& times_seen(h, a, s.slots[c])
    &&& tps_seen(h, cfg, l, a, s.slots[c].q)
    &&& crate::slot_paths::slot_on_paths(s.slots[c])
    &&& hs_at(s.slots[c])
    &&& s.slots[c].q.h3s.conn.v_phase_spec() is Open
}

/// No timer of the slot was due when the wait began.
proof fn lemma_slot_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, c: ConnId, a: Seq<Act>, until: Option<u64>, x: Addr)
    requires
        wait_seen(h, cfg, l, s, c, a, until, x),
    ensures
        time_of(h, a) == s.last_now,
        timer_of(s, c) matches Some(t) ==> s.last_now < t,
{
    assert(counts_seen(h, cfg, l, a, s.slots[c], s.last_now, x) && crate::settled::slot_waited(s, c, until)) by {
        reveal(wait_seen);
    }
    assert(home_slot(h, cfg, l, s.slots[c], a, s.last_now, x)) by {
        reveal(counts_seen);
    }
    reveal(home_slot);
    reveal(crate::settled::slot_waited);
}

/// A wait from the view `s` until `until` was to end by slot `c`'s idle end and by its handshake's deadline.
#[verifier::spinoff_prover]
proof fn lemma_slot_set(s: SpecServer, c: ConnId, until: Option<u64>)
    requires
        crate::settled::slot_waited(s, c, until),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        timer_of(s, c) matches Some(t) ==> s.last_now < t,
    ensures
        s.slots[c].q.h3s.conn.v_idle_term() matches Some(d) ==> until matches Some(u) && u <= d && s.last_now < d,
        s.slots[c].q.h3s.conn.v_hs_term() matches Some(d) ==> until matches Some(u) && u <= d && s.last_now < d,
        crate::settled::owes_none(s.slots[c].q),
        crate::dropped::slot_sound(s.slots[c].q),
{
    let k = s.slots[c].q.h3s.conn;
    let r = timer_of(s, c);
    lemma_unfold_v_phase_spec(k);
    lemma_unfold_v_timers_cover(k, r);
    reveal(crate::settled::slot_waited);
    reveal(crate::settled::slot_flushed);
    assert(armed(s, c));
    assert(r matches Some(t) ==> until matches Some(u) && u <= t);
}

/// The half of `wakes_for` about the idle timeout.
#[verifier::spinoff_prover]
proof fn lemma_slot_idles(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, until: Option<u64>, x: Addr)
    requires
        crate::settled::owes_none(s.q),
        counts_seen(h, cfg, l, a, s, now, x),
        times_seen(h, a, s),
        tps_seen(h, cfg, l, a, s.q),
        crate::slot_paths::slot_on_paths(s),
        s.q.h3s.conn.v_phase_spec() is Open,
        time_of(h, a) == now,
        s.q.h3s.conn.v_idle_term() matches Some(d) ==> until matches Some(u) && u <= d && now < d,
    ensures
        idle_end(h, cfg, l, a) matches Some(t) ==> until matches Some(u) && u <= t && time_of(h, a) < t,
{
    lemma_slot_pto(h, cfg, l, s, a, now, x);
    reveal(tps_seen);
    reveal(times_seen);
    assert(current_path(h, cfg, l, a) == x) by {
        reveal(counts_seen);
    }
    let k = s.q.h3s.conn;
    lemma_unfold_v_idle_term(k);
}

/// The half about the handshake's deadline.
#[verifier::spinoff_prover]
proof fn lemma_slot_shakes(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, until: Option<u64>, x: Addr)
    requires
        crate::dropped::slot_sound(s.q),
        counts_seen(h, cfg, l, a, s, now, x),
        times_seen(h, a, s),
        hs_at(s),
        s.q.h3s.conn.v_phase_spec() is Open,
        time_of(h, a) == now,
        s.q.h3s.conn.v_hs_term() matches Some(d) ==> until matches Some(u) && u <= d && now < d,
    ensures
        !hs_complete(h, cfg, l, a) ==> (until matches Some(u) && u <= hs_deadline(time_of(h, a.take(1)))) && time_of(h, a) < hs_deadline(
            time_of(h, a.take(1)),
        ),
{
    reveal(times_seen);
    reveal(counts_seen);
    let k = s.q.h3s.conn;
    lemma_unfold_v_hs_term(k);
    lemma_unfold_v_hs_dl_spec(k);
    lemma_unfold_v_live(k, PacketKind::OneRtt);
    lemma_sound_told(s.q);
}

/// The timers of a slot whose connection was open when the wait began: the wait ended by both.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_wakes(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, c: ConnId, a: Seq<Act>, until: Option<u64>, x: Addr)
    requires
        wait_seen(h, cfg, l, s, c, a, until, x),
    ensures
        wakes_for(h, cfg, l, a, until),
{
    reveal(wait_seen);
    lemma_slot_early(h, cfg, l, s, c, a, until, x);
    lemma_slot_set(s, c, until);
    lemma_slot_idles(h, cfg, l, s.slots[c], a, s.last_now, until, x);
    lemma_slot_shakes(h, cfg, l, s.slots[c], a, s.last_now, until, x);
    reveal(wakes_for);
}

pub proof fn lemma_slot_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        hs_at(run[k].slots[c]),
{
    assert(run.len() == units.len() + 1);
    assert(handshakes_ok(run, units));
    reveal(handshakes_ok);
    assert(slots_at(run[k]));
    assert(slot_from(run[k].cfg.reset_key, run[k].slots[c]));
}

/// What the unit says of the state the wait began in.
#[verifier::spinoff_prover]
pub proof fn lemma_read_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && (e matches Ev::Clock { slept, .. } && slept == Some(until)),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        crate::settled::clocked_ok(run[k], Some(until)),
        crate::settled::slot_waited(run[k], c, until),
        crate::settled::slot_flushed(run[k], c),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        hs_at(run[k].slots[c]),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
{
    let s = run[k];
    assert(unit_ok(s, units[k], run[k + 1]));
    lemma_led_heard(h, cfg, run, units, k);
    assert(led_of(run, units, k).0.who.dom().contains(c));
    assert(s.slots.contains_key(c));
    lemma_view_slot(h, cfg, run, units, k, c);
    crate::settled::lemma_waited_slot(s, c, until);
    reveal(crate::settled::slot_waited);
    reveal(crate::settled::slot_flushed);
}

/// What is so of a slot at every view of the run.
pub proof fn lemma_view_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        hs_at(run[k].slots[c]),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
{
    lemma_slot_from(h, cfg, run, units, k, c);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    reveal(crate::slot_paths::slots_on_paths);
}

/// What the acts of the life tell of the slot's timers, at the view the wait began in.
pub proof fn lemma_read_times(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        times_seen(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c]),
{
    hide(server_ok_run);
    let (s, w, fs) = (run[k], led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    let (a, b) = (fs[j], w.ls[j].acts);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_idled(h, cfg, run, units, k);
    lemma_started(h, cfg, run, units, k);
    assert(b.len() > 0 && starts(b)) by {
        assert(ticks_ok(s.hist, w.ls[j]));
    }
    assert(starts(a) && strip(a) == strip(b)) by {
        reveal(wholes);
    }
    lemma_strip_len(a);
    lemma_strip_len(b);
    lemma_blind_idle(h, a);
    lemma_blind_idle(h, b);
    lemma_first_time(h, a, b);
    reveal(times_seen);
    reveal(idled_at);
    reveal(started_at);
}

/// The same of a view: `ls` are the lives at the end.
#[verifier::spinoff_prover]
proof fn lemma_view_tps(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, ls: Seq<Life>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        tps_as(w, ls),
        w.who.contains_key(c),
        exists|od: Seq<u8>, at: int| #[trigger] crate::tp_ids::ids_told(h, cfg, ls[w.who[c]].tp, od, at),
        crate::dropped::slot_sound(s.slots[c].q),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w, w.who[c], x),
    ensures
        tps_seen(h, cfg, ls[w.who[c]], fs[w.who[c]], s.slots[c].q),
{
    hide(their_tp);
    hide(their_mad);
    let j = w.who[c];
    let (q, l) = (s.slots[c].q, ls[j]);
    assert(0 <= j < w.ls.len() && l.tp == w.ls[j].tp);
    lemma_before_unit(h, cfg, l, s, w, fs, c, x);
    assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
    assert(tls(h, cfg, l, fs[j]).1 == answers(q.log)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    reveal(tps_seen);
    lemma_tps(h, cfg, q, s.hist, s.cfg, w.ls[j]);
}

/// The client's max_ack_delay, by a life's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_view_mad(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, ls: Seq<Life>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        tps_as(w, ls),
        w.who.contains_key(c),
        crate::dropped::slot_sound(s.slots[c].q),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w, w.who[c], x),
    ensures
        s.slots[c].q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, ls[w.who[c]], fs[w.who[c]]).1),
{
    hide(their_tp);
    hide(their_mad);
    let j = w.who[c];
    let (q, l) = (s.slots[c].q, ls[j]);
    assert(0 <= j < w.ls.len() && l.tp == w.ls[j].tp);
    assert(homebody(h, w.ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_before_unit(h, cfg, l, s, w, fs, c, x);
    assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
    assert(tls(h, cfg, l, fs[j]).1 == answers(q.log) && quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    lemma_sound_told(q);
    lemma_theirs(q);
}

/// Where a view stands in its run.
pub proof fn lemma_read_seen(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        seen_at(h, cfg, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
        world_ok(run[k], led_of(run, units, k).0),
        run[k].hist.is_prefix_of(h),
{
    hide(server_ok_run);
    hide(seen_at);
    lemma_led_heard(h, cfg, run, units, k);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, k);
    lemma_seen_at(h, cfg, run, units, k);
    crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
}

/// ... and of the transport parameters.
pub proof fn lemma_read_tps(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        0 <= k < units.len(),
        crate::dropped::slot_sound(run[k].slots[c].q),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        tps_seen(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(seen_at);
    hide(tps_as);
    lemma_read_seen(h, cfg, run, units, k);
    let j = led_of(run, units, k).0.who[c];
    assert(0 <= j < ts.len() && ts[j].tp == ls[j].tp) by {
        reveal(world_ok);
        reveal(tps_as);
        assert(led_of(run, units, k).0.ls[j].tp == ts[j].tp);
    }
    crate::reasons::lemma_began(h, cfg, ts, j);
    lemma_view_tps(h, cfg, run[k], led_of(run, units, k).0, whole_of(run, units, k), ls, c, x);
}

/// ... and of its loss recovery.
pub proof fn lemma_read_counts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
        counts_seen(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c],
            run[k].last_now, x),
{
    hide(server_ok_run);
    hide(tps_as);
    hide(viewed);
    reveal(counts_seen);
    lemma_viewed(h, cfg, ls, run, units, k, c, x);
    lemma_home_rtt(h, cfg, ls, run, units, k, c, x);
    lemma_home_tally(h, cfg, ls, run, units, k, c);
}

/// The life at the wait: the slot it had then.
proof fn lemma_read_wait(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && (e matches Ev::Clock { slept, .. } && slept == Some(until)),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        wait_seen(h, cfg, ls[led_of(run, units, k).0.who[c]], run[k], c, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], until, x),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(tps_as);
    hide(led_of);
    hide(whole_of);
    hide(crate::slot_paths::slot_on_paths);
    hide(hs_at);
    let j = led_of(run, units, k).0.who[c];
    lemma_read_state(h, cfg, run, units, k, c, until);
    lemma_read_times(h, cfg, run, units, k, c);
    lemma_read_counts(h, cfg, run, units, ls, k, c, x);
    lemma_read_tps(h, cfg, run, units, ts, ls, k, c, x);
    reveal(wait_seen);
}

pub proof fn lemma_first_time(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() > 0 && b.len() > 0,
        strip(a) == strip(b),
        starts(a) && starts(b),
    ensures
        time_of(h, a.take(1)) == time_of(h, b.take(1)),
{
    lemma_strip_len(a);
    lemma_strip_len(b);
    let (c, d) = (a.take(1), b.take(1));
    assert(strip(c) =~= strip(d)) by {
        assert(c.drop_last() =~= Seq::<Act>::empty() && d.drop_last() =~= Seq::<Act>::empty());
        assert(c.last() == a[0] && d.last() == b[0]);
    }
    lemma_blind(h, c);
    lemma_blind(h, d);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// A life whose client stayed to the end had stayed at every view.
pub proof fn lemma_stayed_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, m: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        tps_as(led_of(run, units, m).0, ls),
        stayed(h, led_of(run, units, m).0, j, x),
    ensures
        tps_as(led_of(run, units, k).0, ls),
        stayed(h, led_of(run, units, k).0, j, x),
    decreases m - k,
{
    hide(server_ok_run);
    if k < m {
        lemma_led_lens(h, cfg, run, units, k, m - 1);
        crate::home_used::lemma_life_back(h, cfg, ls, run, units, m - 1, j, x);
        lemma_stayed_at(h, cfg, run, units, ls, k, m - 1, j, x);
    }
}

pub proof fn lemma_led_lens(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
    ensures
        led_of(run, units, k).0.ls.len() <= led_of(run, units, m).0.ls.len(),
    decreases m - k,
{
    hide(server_ok_run);
    if k < m {
        lemma_led_lens(h, cfg, run, units, k, m - 1);
        lemma_went_on(h, cfg, run, units, m - 1);
        lemma_went_grows(h, run[m - 1], units[m - 1], run[m], led_of(run, units, m - 1).0, led_of(run, units, m).0);
    }
}

/// Something only an open connection does, after view `k`: the life's connection was open there.
#[verifier::spinoff_prover]
pub proof fn lemma_open_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        works_on(whole_of(run, units, units.len() as int)[j], whole_of(run, units, k)[j].len() as int),
    ensures
        !shut_at(run[k], led_of(run, units, k).0, j),
{
    hide(server_ok_run);
    let n = units.len() as int;
    if shut_at(run[k], led_of(run, units, k).0, j) {
        lemma_quiet_on(h, cfg, run, units, k, n, j);
        lemma_wholes_upto(h, cfg, run, units, k, n);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        let (a, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, n).0.ls[j].acts);
        let (f, g) = (whole_of(run, units, k)[j], whole_of(run, units, n)[j]);
        assert(strip(f) == strip(a) && strip(g) == strip(b) && f.is_prefix_of(g)) by {
            reveal(wholes);
        }
        let i = choose|i: int| f.len() <= i < g.len() && #[trigger] live_act(g[i]);
        let v = lemma_place(b, g, i);
        assert(live_act(b[v]));
        if v < a.len() {
            lemma_strip_take(b, v, a.len() as int);
            lemma_strip_take(g, f.len() as int, i);
            assert(b.take(a.len() as int) =~= a && g.take(f.len() as int) =~= f);
        }
        assert(false);
    }
}

/// Nothing to end the life by view `k`, where the server waited: its connection was open there.
#[verifier::spinoff_prover]
proof fn lemma_open_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, j: int)
    requires
        crate::gone_told::run_told(h, cfg, run, units, ts),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && e is Clock && e->slept is Some,
        0 <= j < led_of(run, units, k).0.ls.len(),
        led(led_of(run, units, k).0, j),
        !moved_about(h, ts[j]),
        !gone_else(h, whole_of(run, units, k)[j], run[k].hist.len() as int),
    ensures
        !shut_at(run[k], led_of(run, units, k).0, j),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(crate::gone_told::run_told);
    }
    let w = led_of(run, units, k).0;
    let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
    lemma_led_heard(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
    }
    if !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open) {
        crate::gone_told::lemma_shut_why(h, cfg, run, units, ts, k, c);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        let (a, f) = (w.ls[j].acts, whole_of(run, units, k)[j]);
        assert(strip(f) == strip(a) && starts(f) && starts(a)) by {
            reveal(wholes);
        }
        crate::blind_gone::lemma_rest_else(h, a, f, run[k].hist.len() as int);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_woken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        crate::gone_told::run_told(h, cfg, run, units, ts),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        !moved_about(h, ts[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        woken_by(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let l = ls[j];
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> woke_by(h, cfg, l, at, until)) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            if until_tick(l, at) is Some && waits_open(h, l, until_tick(l, at)->0, at) {
                let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
                let a = l.acts.take(i);
                assert(until_tick(l, at) == Some(a));
                let k = lemma_read_unit(h, cfg, run, units, n, j, i, at);
                let w = led_of(run, units, k).0;
                if works_on(l.acts, i) {
                    lemma_open_then(h, cfg, run, units, k, j);
                } else {
                    lemma_open_there(h, cfg, run, units, ts, k, j);
                }
                let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open;
                lemma_stayed_at(h, cfg, run, units, ts, k, n, j, x);
                lemma_stayed_at(h, cfg, run, units, ls, k, n, j, x);
                lemma_read_wait(h, cfg, run, units, ts, ls, k, c, x, until);
                lemma_slot_wakes(h, cfg, ls[j], run[k], c, whole_of(run, units, k)[j], until, x);
            }
        }
    }
    reveal(woken_by);
}

} // verus!
