//! The connection IDs of the lives at a view of the run: each one in use (`master::in_use`), the client's own first choice included, is
//! one the connection that leads the life has (`theorem::holds_id`), and no two connections have one (`theorem::ids_own`). So no ID in
//! use names two lives (`ids_apart`), and an Initial answered with a Retry names no life by its first ID (`retry_first`).
//! docs/areas/cl-quicens2.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::named::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::was_got;
#[cfg(verus_keep_ghost)]
use quictls::drawn::{draws_of, first_held};

verus! {

/// A life that opened no Handshake packet: its connection still has the client's first ID.
proof fn lemma_life_first(s: SpecServer, w: World, c: ConnId)
    requires
        heard_ok(s, w),
        w.who.contains_key(c),
        forall|i: int| 0 <= i < w.ls[w.who[c]].acts.len() ==> !((#[trigger] w.ls[w.who[c]].acts[i]) matches Act::Opened { p, .. } && p.kind
            is Handshake),
    ensures
        first_held(s.slots[c].q, w.ls[w.who[c]].odcid),
{
    let (l, log, k) = (w.ls[w.who[c]], s.slots[c].q.log, PacketKind::Handshake);
    reveal(heard_ok);
    reveal(told_by);
    assert(slot_told(s.hist, s.cfg, l, s.slots[c].q));
    lemma_got_same(raw(s.hist, l.acts), log, k);
    assert forall|pn: u64| !#[trigger] was_got(log, k, pn) by {
        lemma_opened_raw(s.hist, l.acts, k, pn);
        assert(was_got(raw(s.hist, l.acts), k, pn) == was_got(log, k, pn));
    }
}

/// An ID in use of a life there is one its connection has.
proof fn lemma_use_held(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, x: Seq<u8>)
    requires
        heard_ok(s, w),
        world_ok(s, w),
        drawn_for(s, w),
        w.who.contains_key(c),
        in_use(h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts, x),
    ensures
        holds_id(s.slots[c].q, x),
{
    let l = w.ls[w.who[c]];
    if given_in_use(h, l.acts, x) {
        lemma_issued_gives(h, l.acts, x);
        let i = choose|i: int| 0 <= i < l.acts.len() && act_gives(#[trigger] l.acts[i], x);
        reveal(drawn_for);
        assert(act_gives(w.ls[w.who[c]].acts[i], x));
        assert(draws_of(s.slots[c].q).contains(x));
    } else {
        lemma_life_first(s, w, c);
    }
}

/// `ids_apart`.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run.len() == units.len() + 1,
        lives_are(run, units, ls),
        ids_own(run.last()),
        0 <= j < k < ls.len(),
    ensures
        ids_apart(h, cfg, ls[j], ls[k]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (s, w) = (run[n], led_of(run, units, n).0);
    reveal(lives_are);
    lemma_led_heard(h, cfg, run, units, n);
    lemma_drawn_for(h, cfg, run, units, n);
    if !(ls[j].acts.last() is Gone) && !(ls[k].acts.last() is Gone) {
        assert(!over(w.ls[j]) && !over(w.ls[k]));
        let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
        let d = choose|d: ConnId| #[trigger] w.who.contains_key(d) && w.who[d] == k;
        assert(s.slots.dom().contains(c) && s.slots.dom().contains(d));
        assert forall|x: Seq<u8>| #[trigger] in_use(h, cfg, ls[j], ls[j].acts, x) implies !in_use(h, cfg, ls[k], ls[k].acts, x) by {
            lemma_use_held(h, cfg, s, w, c, x);
            if in_use(h, cfg, ls[k], ls[k].acts, x) {
                lemma_use_held(h, cfg, s, w, d, x);
                reveal(ids_own);
                assert(s.slots.contains_key(c) && s.slots.contains_key(d));
            }
        }
    }
}

/// In a turn whose datagram is still to come, a packet of the handshake that a life opened came before the turn's clock read.
#[verifier::spinoff_prover]
proof fn lemma_opened_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: int, e: int, i: int)
    requires
        ticks_ok(h, l),
        all_came(h, cfg, l),
        turn_at(h, r),
        0 <= e < l.acts.len(),
        l.acts[e] == (Act::Tick { at: r - 1 }),
        0 <= i < l.acts.len(),
        l.acts[i] matches Act::Opened { p, .. } && p.kind is Handshake,
    ensures
        i < e,
{
    if i > e {
        let a = l.acts.take(i);
        let at = l.acts[i]->Opened_at;
        reveal(all_came);
        assert(came(h, cfg, l, a, l.acts[i]));
        lemma_tick_last(a);
        assert(a[e] is Tick);
        let t = last_tick(a)->0;
        let m = choose|m: int| 0 <= m < a.len() && #[trigger] a[m] == (Act::Tick { at: t }) && forall|k: int| m < k < a.len() ==> !(
        #[trigger] a[k] is Tick);
        assert(m >= e);
        assert(l.acts[m] == (Act::Tick { at: t }));
        if m > e {
            assert(r - 1 < t);
            assert(h[t] is Clock);
            assert(t != r);
        }
        assert(tick_of(h, at) == r - 1);
        if at > 0 {
            lemma_tick_before(h, at);
        }
        assert(at >= r - 1);
        assert(at != r - 1 && at != r);
    }
}

/// Life `j` is not named by an ID its connection has not.
#[verifier::spinoff_prover]
pub proof fn lemma_one_unnamed(s: SpecServer, w: World, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, r: int, x: Seq<u8>)
    requires
        s.cfg == cfg,
        world_ok(s, w),
        heard_ok(s, w),
        later(s.hist.len() as int, w.ls, ls),
        s.hist.is_prefix_of(h),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        turn_at(s.hist, r),
        tick_of(h, s.hist.len() as int) == r - 1,
        unheld(s, w, j, x),
    ensures
        !names_first(h, cfg, ls[j], s.hist.len() as int, x),
{
    let (n, m, t) = (s.hist.len() as int, ls[j], r - 1);
    if names_first(h, cfg, m, n, x) {
        assert(s.hist[t] == h[t]);
        if let Some(a) = until_tick(m, t) {
            let e = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
            assert(m.acts[e] == (Act::Tick { at: t }));
            assert(born(m) < t);
        }
        lemma_there(s, w, h, ls, j);
        let l = w.ls[j];
        assert(life_told(s.hist, s.cfg, l)) by {
            reveal(heard_ok);
        }
        assert(ticks_ok(s.hist, l));
        assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
        assert(born(l) == born(m));
        assert(s.hist[born(l)] is Recv) by {
            reveal(all_came);
            assert(came(s.hist, cfg, l, l.acts.take(0), l.acts[0]));
        }
        // born in this turn: no datagram came in it yet
        assert(until_tick(m, t) is Some);
        let a = until_tick(m, t)->0;
        let e = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
        assert(a == m.acts.take(e));
        assert(ticked(l, t));
        let e2 = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: t });
        assert(m.acts.take(l.acts.len() as int)[e2] == l.acts[e2]);
        assert(e == e2);
        let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
        assert forall|i: int| 0 <= i < l.acts.len() implies !((#[trigger] l.acts[i]) matches Act::Opened { p, .. } && p.kind is Handshake) by {
            if l.acts[i] matches Act::Opened { p, .. } && p.kind is Handshake {
                lemma_opened_before(s.hist, cfg, l, r, e, i);
                assert(m.acts.take(l.acts.len() as int)[i] == l.acts[i]);
                assert(a[i] == l.acts[i]);
                assert(discarded(h, cfg, m, a, PacketKind::Initial));
            }
        }
        lemma_life_first(s, w, c);
        assert(s.slots.dom().contains(c));
        assert(holds_id(s.slots[c].q, x));
    }
}

/// The turn of the unit that takes a datagram (apart from `lemma_turn_tick` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_turn_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        turn_at(run[k].hist, place_of(run, units, k).0),
        1 <= place_of(run, units, k).0 <= run[k].hist.len(),
{
    hide(server_ok_run);
    let p = place_of(run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    lemma_turn_at(run[k].hist, units[k], p);
}

/// Where the unit that takes a datagram took its turn, and the clock read before it. Apart from `lemma_first_unnamed`, which is at
/// the cap with it in the whole crate.
#[verifier::spinoff_prover]
proof fn lemma_turn_tick(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
    ensures
        turn_at(run[k].hist, place_of(run, units, k).0),
        tick_of(h, run[k].hist.len() as int) == place_of(run, units, k).0 - 1,
{
    hide(server_ok_run);
    hide(unit_ok);
    lemma_turn_taken(h, cfg, run, units, k);
    let s = run[k];
    let n = s.hist.len() as int;
    let p = place_of(run, units, k);
    let r = p.0;
    assert forall|i: int| r - 1 < i <= n implies !(#[trigger] h[i] is Clock) by {
        if i < n {
            assert(s.hist[i] == h[i]);
        }
    }
    assert(s.hist[r - 1] == h[r - 1]);
    lemma_tick_at(h, r - 1, n);
}

/// A connection ID that no connection has when a datagram comes is no life's first one.
#[verifier::spinoff_prover]
pub proof fn lemma_first_unnamed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, ls: Seq<Life>, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        unissued(run[k], x),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> !names_first(h, cfg, #[trigger] ls[j], run[k].hist.len() as int, x),
{
    hide(server_ok_run);
    let s = run[k];
    let w = led_of(run, units, k).0;
    let n = s.hist.len() as int;
    let p = place_of(run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_turn_tick(h, cfg, run, units, k);
    let r = p.0;
    reveal(lives_are);
    assert forall|j: int| 0 <= j < ls.len() implies !names_first(h, cfg, #[trigger] ls[j], n, x) by {
        lemma_unheld(s, w, j, x);
        lemma_one_unnamed(s, w, h, cfg, ls, j, r, x);
    }
}

} // verus!
