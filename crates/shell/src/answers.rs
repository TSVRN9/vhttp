//! A datagram that no connection takes is answered (`master::answered_ok`, docs/areas/cl-recv.md): the route table sends one to a
//! connection only for an ID or a reset token of that connection's (`id_table`, `token_table`), and the life of a slot there is one
//! there for the master, with the frames and the IDs that the slot's connection has.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::credit::bare;
#[cfg(verus_keep_ghost)]
use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::id_table::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::named::*;
#[cfg(verus_keep_ghost)]
use crate::taken::{lemma_added, lemma_prefix, took};
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::woven::whole;
use crate::token_table::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::rfc_tokens::has_token;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quic::route::{find_key, reset_of};
#[cfg(verus_keep_ghost)]
use quic::stateless::{rfc_reset_answer, rfc_reset_dcid, rfc_version_negotiation};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::drawn::{draws_of, token_given};

verus! {

// =====================================================================================================================
// A life goes when its slot does
// =====================================================================================================================

/// From the lives `a` of a view to the later `b`: one that was not over then went at event `n` or after.
#[verifier::opaque]
pub open spec fn gone_later(n: int, a: Seq<Life>, b: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < a.len() && !over(a[j]) && over(#[trigger] b[j]) ==> n <= b[j].acts.last()->Gone_at
}

/// What is filled in beside the acts leaves them.
proof fn lemma_filled_acts(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int)
    requires
        0 <= j < acts_next(old, u, new, r.0).ls.len(),
    ensures
        led_next(old, u, new, p, r).0.who == acts_next(old, u, new, r.0).who,
        led_next(old, u, new, p, r).0.ls.len() == acts_next(old, u, new, r.0).ls.len(),
        led_next(old, u, new, p, r).0.ls[j].acts == acts_next(old, u, new, r.0).ls[j].acts,
{
    reveal(led_next);
}

/// A unit that ends a life drops its slot, now.
#[verifier::spinoff_prover]
proof fn lemma_gone_unit(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int)
    requires
        unit_step(old, u, new),
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, p, r).0),
        0 <= j < r.0.ls.len(),
        !over(r.0.ls[j]),
        over(led_next(old, u, new, p, r).0.ls[j]),
    ensures
        led_next(old, u, new, p, r).0.ls[j].acts.last() == (Act::Gone { at: old.hist.len() as int }),
{
    let w = r.0;
    let w2 = led_next(old, u, new, p, r).0;
    let (a, b) = (moved_next(old, u, new, w), acts_next(old, u, new, w));
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(w.ls.len() <= a.ls.len()) by {
        reveal(moved_next);
    }
    assert(j < b.ls.len());
    lemma_filled_acts(old, u, new, p, r, j);
    assert(led(w, j));
    let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
    assert(old.slots.dom().contains(c));
    reveal(moved_next);
    if new.slots.contains_key(c) {
        assert(w2.who.dom().contains(c));
        assert(w2.who[c] == j);
        assert(false);
    }
    if !(u is Slot) {
        lemma_unit_kept(old, u, new);
        reveal(table_kept);
        assert(false);
    }
    assert(a.ls[j].acts.last() == (Act::Gone { at: old.hist.len() as int }));
    assert(crate::h3_told::said_on(a.ls[j], b.ls[j]));
    if b.ls[j].acts.len() > a.ls[j].acts.len() {
        assert(crate::h3_told::is_said(b.ls[j].acts[b.ls[j].acts.len() - 1]));
    }
}

/// One unit keeps `gone_later`.
proof fn lemma_gone_step(n: int, a: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        gone_later(n, a, r.0.ls),
        grows(a, r.0.ls),
        n <= old.hist.len(),
        unit_step(old, u, new),
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, p, r).0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
    ensures
        gone_later(n, a, led_next(old, u, new, p, r).0.ls),
{
    reveal(gone_later);
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    assert forall|j: int| 0 <= j < a.len() && !over(a[j]) && over(#[trigger] w2.ls[j]) implies n <= w2.ls[j].acts.last()->Gone_at by {
        if over(w.ls[j]) {
            lemma_over_stays(old.hist, new.hist, w.ls[j], w2.ls[j]);
        } else {
            lemma_gone_unit(old, u, new, p, r, j);
        }
    }
}

/// A life that is over does no more.
proof fn lemma_over_stays(h: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life)
    requires
        life_grows(l, m),
        ticks_ok(h, l),
        ticks_ok(h2, m),
        over(l),
    ensures
        m.acts.last() == l.acts.last(),
{
    let e = l.acts.len() - 1;
    assert(m.acts.take(l.acts.len() as int)[e] == l.acts[e]);
    assert(m.acts[e] is Gone);
    assert(e == m.acts.len() - 1);
}

/// One unit of the run.
#[verifier::spinoff_prover]
proof fn lemma_gone_unit_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k0 < k <= units.len(),
        gone_later(run[k0].hist.len() as int, led_of(run, units, k0).0.ls, led_of(run, units, k - 1).0.ls),
    ensures
        gone_later(run[k0].hist.len() as int, led_of(run, units, k0).0.ls, led_of(run, units, k).0.ls),
{
    hide(server_ok_run);
    lemma_later(h, cfg, run, units, k0, k - 1);
    lemma_led_step(h, cfg, run, units, k - 1);
    let r = led_of(run, units, k - 1);
    assert(grows(led_of(run, units, k0).0.ls, r.0.ls)) by {
        reveal(later);
    }
    lemma_gone_step(run[k0].hist.len() as int, led_of(run, units, k0).0.ls, run[k - 1], units[k - 1], run[k], place_of(run, units, k - 1), r);
}

/// From view `k0` on.
pub proof fn lemma_gone_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k0 <= k <= units.len(),
    ensures
        gone_later(run[k0].hist.len() as int, led_of(run, units, k0).0.ls, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > k0 {
        lemma_gone_later(h, cfg, run, units, k0, k - 1);
        lemma_gone_unit_of(h, cfg, run, units, k0, k);
    } else {
        reveal(gone_later);
    }
}

/// The life of a slot there when unit `k` takes the datagram `h[at]` up is one there for the master.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_alive(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Dropped,
        run[k].slots.contains_key(c),
    ensures
        ({
            let (w, n) = (led_of(run, units, k).0, run[k].hist.len() as int);
            let j = w.who[c];
            &&& w.who.contains_key(c)
            &&& 0 <= j < w.ls.len()
            &&& alive(h, ls, n).contains(j)
            &&& life_grows(w.ls[j], ls[j])
        }),
{
    hide(server_ok_run);
    let (s, u, new, r) = (run[k], units[k], run[k + 1], led_of(run, units, k));
    let (w, w2) = (r.0, led_of(run, units, k + 1).0);
    let n = s.hist.len() as int;
    lemma_led_step(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    lemma_gone_later(h, cfg, run, units, k + 1, units.len() as int);
    reveal(lives_are);
    reveal(later);
    assert(s.slots.dom().contains(c));
    let j = w.who[c];
    assert(w.who.contains_key(c));
    let (l, m) = (w.ls[j], ls[j]);
    assert(life_grows(l, m) && ticks_ok(s.hist, l));
    assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
    assert(born(m) < n);
    lemma_led_on(s, u, new, place_of(run, units, k), r);
    lemma_unit_kept(s, u, new);
    assert(new.slots.contains_key(c)) by {
        reveal(table_kept);
    }
    lemma_same_who(s, u, new, place_of(run, units, k), r, c);
    assert(!over(w2.ls[j])) by {
        assert(new.slots.dom().contains(c));
        assert(w2.who.contains_key(c));
    }
    if over(m) {
        reveal(gone_later);
        assert(life_grows(w2.ls[j], m));
        assert(new.hist.len() >= n + 1) by {
            lemma_heard_more(s, u, new);
        }
    }
    assert(!gone_by(m, n));
}

/// Slot `c`, there at view `k` and two units on, when the server has read the clock and drawn: its life is one alive at that draw.
#[verifier::spinoff_prover]
pub proof fn lemma_alive_at_draw(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k && k + 2 < units.len(),
        units[k] is Observe && units[k + 1] is Observe,
        run[k].slots.contains_key(c) && run[k + 2].slots.contains_key(c),
        run[k + 2].hist.len() == run[k].hist.len() + 2,
    ensures
        ({
            let (w, n) = (led_of(run, units, k).0, run[k].hist.len() as int);
            let j = w.who[c];
            &&& w.who.contains_key(c)
            &&& 0 <= j < w.ls.len()
            &&& alive(h, ls, n + 1).contains(j)
            &&& led_of(run, units, k + 2).0.who.contains_key(c) && led_of(run, units, k + 2).0.who[c] == j
            &&& life_grows(w.ls[j], ls[j])
        }),
{
    hide(server_ok_run);
    let (s, r) = (run[k], led_of(run, units, k));
    let (w, w2) = (r.0, led_of(run, units, k + 2).0);
    let n = s.hist.len() as int;
    lemma_led_step(h, cfg, run, units, k);
    lemma_led_step(h, cfg, run, units, k + 1);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_later(h, cfg, run, units, k + 2, units.len() as int);
    lemma_gone_later(h, cfg, run, units, k + 2, units.len() as int);
    reveal(lives_are);
    reveal(later);
    assert(s.slots.dom().contains(c));
    let j = w.who[c];
    assert(w.who.contains_key(c));
    let (l, m) = (w.ls[j], ls[j]);
    assert(life_grows(l, m) && ticks_ok(s.hist, l));
    assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
    assert(born(m) < n);
    let (s1, s2) = (run[k + 1], run[k + 2]);
    assert(s1.slots.contains_key(c)) by {
        assert(unit_ok(s, units[k], s1)) by {
            reveal(server_ok_run);
        }
    }
    assert forall|i: int| k <= i <= k + 2 implies (#[trigger] run[i]).slots.contains_key(c) by {
        assert(i == k || i == k + 1 || i == k + 2);
    }
    crate::new_ids::lemma_life_along(h, cfg, run, units, k, k + 2, c);
    assert(!over(w2.ls[j])) by {
        assert(s2.slots.dom().contains(c));
        assert(w2.who.contains_key(c));
    }
    if over(m) {
        reveal(gone_later);
        assert(life_grows(w2.ls[j], m));
    }
    assert(!gone_by(m, n + 1));
}

/// A datagram's unit adds it to the history.
proof fn lemma_heard_more(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        u is Datagram || u is Dropped,
    ensures
        new.hist.len() > old.hist.len(),
{
    crate::taken::lemma_unit_adds(old, u, new);
}

/// The slot leads the life it led.
pub proof fn lemma_same_who(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId)
    requires
        world_ok(old, r.0),
        unit_step(old, u, new),
        u is Datagram || u is Dropped,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        led_next(old, u, new, p, r).0.who.contains_key(c),
        led_next(old, u, new, p, r).0.who[c] == r.0.who[c],
{
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(led_next);
    reveal(moved_next);
    assert(old.slots.dom().contains(c));
    assert(r.0.who.dom().contains(c));
    if u is Datagram && new.slots != old.slots {
        let n = new_slot(old, new);
        if shell_route(old, u->Datagram_d, u->Datagram_from) is NewInitial {
            assert(new.slots.contains_key(n) && !old.slots.contains_key(n));
        }
    }
}

// =====================================================================================================================
// What a slot's connection was given is in its life
// =====================================================================================================================

/// A frame received is one of a packet opened.
pub proof fn lemma_frame_from(h: Seq<Ev>, a: Seq<Act>, i: int) -> (x: (int, int))
    requires
        0 <= i < frames_in(h, a).len(),
    ensures
        0 <= x.0 < a.len(),
        a[x.0] matches Act::Opened { p, .. } && 0 <= x.1 < p.frames.len() && p.frames[x.1] == frames_in(h, a)[i].f,
    decreases a.len(),
{
    let b = a.drop_last();
    let n = frames_in(h, b).len() as int;
    if i < n {
        let x = lemma_frame_from(h, b, i);
        assert(a[x.0] == b[x.0]);
        x
    } else {
        (a.len() - 1, i - n)
    }
}

/// A token that a slot's connection registered is one the master's life was given.
#[verifier::spinoff_prover]
pub proof fn lemma_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, t: Seq<u8>) -> (r: (int, int))
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        slots_sound(run[k]),
        run[k].slots.contains_key(c),
        held_token(run[k].slots[c].q, t) || takes_token(run[k].slots[c], ev_data(h[run[k].hist.len() as int]), ev_peer(h[run[k].hist.len() as int])),
        ev_data(h[run[k].hist.len() as int]).len() >= 21,
        t == ev_data(h[run[k].hist.len() as int]).skip(ev_data(h[run[k].hist.len() as int]).len() - 16),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Recv,
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        ends_in_given(h, cfg, ls, run[k].hist.len() as int),
        ({
            let (j, e, n) = (r.0, r.1, run[k].hist.len() as int);
            &&& 0 <= j < ls.len() && had_by(ls[j], n, e) && alive(h, ls, n).contains(j)
            &&& reset_ok(h, ls[j].acts.take(e), n) || held_to(h, ls[j].acts.take(e), ev_data(h[n])) && crate::moved_over::over_moved(h, cfg, ls[j],
                whole(run, units, ls)[j], e, n)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let n = s.hist.len() as int;
    let q = s.slots[c].q;
    let d = ev_data(h[n]);
    lemma_slot_alive(h, cfg, run, units, ls, k, c);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    crate::excused_run::lemma_view_known(h, cfg, run, units, k, c);
    let j = w.who[c];
    let (l, m) = (w.ls[j], ls[j]);
    let e = l.acts.len() as int;
    assert(had_by(m, n, e)) by {
        lemma_led_step(h, cfg, run, units, k);
        lemma_later(h, cfg, run, units, k, units.len() as int);
        reveal(lives_are);
        assert(s.slots.dom().contains(c) && w.who.dom().contains(c));
        crate::tokens_here::lemma_had(s, w, h, ls, j);
    }
    assert(m.acts.take(e) == l.acts);
    assert(slot_sound(q)) by {
        reveal(slots_sound);
    }
    assert(q.v_conn_spec().v_tokens_in_sync()) by {
        assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
        reveal(slots_sound);
        reveal(crate::theorem::tokens_synced);
    }
    if held_token(q, t) {
        crate::tokens_here::lemma_held_here(h, cfg, l, s.slots[c], d);
    } else {
        crate::tokens_here::lemma_taken_here(h, cfg, l, s.slots[c], d, ev_peer(h[n]));
    }
    if q.h3s.conn.v_phase_spec() is Open {
        assert(reset_ok(h, m.acts.take(e), n));
        assert(ends_in_token(h, ls, n));
    } else {
        crate::over_why::lemma_was_over(h, cfg, run, units, ls, k, c, j);
        crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k, c, j);
        assert(had_by(ls[j], n, e) && held_to(h, ls[j].acts.take(e), d));
    }
    (j, e)
}

// =====================================================================================================================
// An ID that a slot's connection drew is its life's
// =====================================================================================================================

/// Distinct strings of 8 bytes are no more than 2^64.
proof fn lemma_eights(g: Seq<Seq<u8>>)
    requires
        g.no_duplicates(),
        forall|i: int| 0 <= i < g.len() ==> (#[trigger] g[i]).len() == 8,
    ensures
        g.len() <= u64::MAX + 1,
{
    let v = Seq::new(g.len(), |i: int| vstd::bytes::spec_u64_from_le_bytes(g[i]) as int);
    vstd::bytes::lemma_auto_spec_u64_to_from_le_bytes();
    assert(v.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && i != j implies v[i] != v[j] by {
            let (x, y) = (vstd::bytes::spec_u64_from_le_bytes(g[i]), vstd::bytes::spec_u64_from_le_bytes(g[j]));
            assert(vstd::bytes::spec_u64_to_le_bytes(x) == g[i]);
            assert(vstd::bytes::spec_u64_to_le_bytes(y) == g[j]);
        }
    }
    v.unique_seq_to_set();
    let r = vstd::set_lib::set_int_range(0, u64::MAX + 1);
    vstd::set_lib::lemma_int_range(0, u64::MAX + 1);
    assert(v.to_set().subset_of(r));
    vstd::set_lib::lemma_len_subset(v.to_set(), r);
}

pub proof fn lemma_draw_place(h: Seq<Ev>, tk: IdPlaces, j: int, g: Seq<Seq<u8>>, l: Life, i: int)
    requires
        conn_ids(h, tk, j, g),
        g.no_duplicates(),
        l.ids == given_of(tk, j),
        0 <= i < g.len(),
    ensures
        i <= u64::MAX,
        l.ids.contains_key(i as u64),
        id_made_at(h, g[i], l.ids[i as u64]),
{
    reveal(conn_ids);
    assert forall|n: int| 0 <= n < g.len() implies (#[trigger] g[n]).len() == 8 by {
        assert(issued(tk, j, n));
    }
    lemma_eights(g);
    assert(issued(tk, j, i));
}

/// An ID of a slot's connection is one of its life.
#[verifier::spinoff_prover]
pub proof fn lemma_draw_issued(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        run[k].slots.contains_key(c),
        draws_of(run[k].slots[c].q).contains(x),
    ensures
        issued_id(h, ls[led_of(run, units, k).0.who[c]], x),
{
    hide(server_ok_run);
    let (s, r) = (run[k], led_of(run, units, k));
    let w = r.0;
    lemma_slot_alive(h, cfg, run, units, ls, k, c);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(id_places_told(s, w, r.2, drawn_to(run, units, k))) by {
        reveal(led_at);
    }
    let j = w.who[c];
    let g = draws_of(s.slots[c].q);
    let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
    assert(w.ls[j].ids == given_of(r.2, j));
    lemma_draw_place(s.hist, r.2, j, g, w.ls[j], i);
    lemma_made_later(s.hist, h, x, w.ls[j].ids[i as u64]);
    let n = i as u64;
    assert(w.ls[j].ids.dom().contains(n));
    assert(ls[j].ids.contains_key(n) && ls[j].ids[n] == w.ls[j].ids[n]);
}

// =====================================================================================================================
// The answers
// =====================================================================================================================

/// `answered_ok`, from the unit that took the datagram up.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_answered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        1 <= at < h.len(),
        h[at] is Recv,
    ensures
        answered_ok(h, cfg, ls, at),
{
    let k = lemma_added(h, cfg, run, units, at);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (now, from, d) = (h[at]->Recv_now, h[at]->Recv_from, h[at]->Recv_bytes);
    lemma_prefix(h, cfg, run, units, k + 1);
    assert(old.hist.is_prefix_of(h));
    lemma_answered_unit(h, cfg, run, units, ls, k, at);
}

/// `lemma_lift_answered` once the unit `k` that took the datagram up is found (apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_answered_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        1 <= at < h.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
    ensures
        answered_ok(h, cfg, ls, at),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (now, from, d) = (h[at]->Recv_now, h[at]->Recv_from, h[at]->Recv_bytes);
    if route_spec(old.route, d) is Reset {
        lemma_answered_reset(h, cfg, run, units, ls, k, at);
        return;
    }
    if shell_route(old, d, from) is Reset {
        let _ = lemma_owner_taken(h, cfg, run, units, ls, k, at);
        lemma_answered_given(h, cfg, ls, at);
        return;
    }
    lemma_answered_else(h, cfg, run, units, ls, k, at);
}

/// No unit but a datagram's has a token route, save a starved one whose Initial came past a token of another address: owed nothing here.
#[verifier::spinoff_prover]
proof fn lemma_answered_past(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, at: int)
    requires
        unit_ok(old, u, new),
        0 <= at < h.len(),
        h[at] is Recv,
        took(old, u, new, ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        route_spec(old.route, ev_data(h[at])) is Reset,
        route_spec(old.route, ev_data(h[at])) matches SpecRoute::Reset(c) ==> !(u is Datagram),
    ensures
        answered_ok(h, cfg, ls, at),
{
    hide(route_spec);
    let (now, from, d) = (h[at]->Recv_now, h[at]->Recv_from, h[at]->Recv_bytes);
    lemma_dropped_initial(old, u, new, d, from, now);
    crate::theorem::lemma_new_initial(old, d, from);
    lemma_initial_unanswered(d);
    reveal(answered_ok);
}

/// ... of any other (`lemma_answered_else` with the history as a prefix: its equality with `h.take` is costly to show in a large context).
#[verifier::spinoff_prover]
proof fn lemma_answered_moved_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, at: int)
    requires
        moved_pre(h, cfg, run, units, ls, ms, k, at),
        !(route_spec(run[k].route, h[at]->Recv_bytes) is Reset),
        !(shell_route(run[k], h[at]->Recv_bytes, h[at]->Recv_from) is Reset),
    ensures
        crate::blind_recv::answered_body(h, cfg, ls, at),
{
    reveal(moved_pre);
    assert(run[k + 1].hist =~= h.take(run[k + 1].hist.len() as int));
    lemma_answered_else(h, cfg, run, units, ls, k, at);
}

/// ... of a datagram with a token of a connection's (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_answered_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        1 <= at < h.len(),
        h[at] is Recv,
        route_spec(run[k].route, h[at]->Recv_bytes) is Reset,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
    ensures
        answered_ok(h, cfg, ls, at),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (now, from, d) = (h[at]->Recv_now, h[at]->Recv_from, h[at]->Recv_bytes);
    let c = route_spec(old.route, d)->Reset_0;
    if u is Datagram {
        assert(unit_turn(old, u));
        let _ = lemma_token_taken(h, cfg, run, units, ls, k, c, d);
        lemma_answered_given(h, cfg, ls, at);
    } else {
        assert(unit_ok(old, u, new));
        lemma_answered_past(h, cfg, ls, old, u, new, at);
    }
}

/// A token's route that no datagram's unit took is owed nothing (`lemma_dropped_initial`).
#[verifier::spinoff_prover]
proof fn lemma_starved_body(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        0 <= k < units.len(),
        unit_ok(run[k], units[k], run[k + 1]),
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        !(units[k] is Datagram),
        route_spec(run[k].route, ev_data(h[at])) is Reset,
    ensures
        crate::blind_recv::answered_body(h, cfg, ls, at),
{
    hide(route_spec);
    let d = ev_data(h[at]);
    lemma_dropped_initial(run[k], units[k], run[k + 1], d, ev_peer(h[at]), ev_now(h[at]));
    crate::theorem::lemma_new_initial(run[k], d, ev_peer(h[at]));
    lemma_initial_unanswered(d);
}

/// What `lemma_answered_moved`'s parts need, as one: matching each of them at a call is costly here.
#[verifier::opaque]
spec fn moved_pre(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, at: int) -> bool {
    &&& run_told(h, cfg, run, units, ls)
    &&& one_clock(h)
    &&& server_ok_run(h, cfg, run, units)
    &&& run_ok(h, cfg, run, units)
    &&& lives_are(run, units, ls)
    &&& forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j])
    &&& ms == whole(run, units, ls)
    &&& crate::blind_recv::both_timed(h, ls, ms)
    &&& 1 <= at < h.len()
    &&& h[at] is Recv
    &&& 0 <= k < units.len()
    &&& at == run[k].hist.len()
    &&& at < run[k + 1].hist.len()
    &&& run[k].hist.is_prefix_of(h)
    &&& run[k + 1].hist.len() <= h.len()
    &&& run[k + 1].hist.is_prefix_of(h)
    &&& took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at]))
}

/// The same of each datagram, a token's end of it read by the whole lives `ms` (`blind_recv::recv_moved`).
#[verifier::spinoff_prover]
pub proof fn lemma_answered_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        ms == whole(run, units, ls),
        crate::blind_recv::both_timed(h, ls, ms),
        1 <= at < h.len(),
        h[at] is Recv,
    ensures
        ends_in_given(h, cfg, ms, at) || crate::blind_recv::answered_body(h, cfg, ls, at),
{
    hide(route_spec);
    hide(server_ok_run);
    let k = lemma_unit_at(h, cfg, run, units, at);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (now, from, d) = (h[at]->Recv_now, h[at]->Recv_from, h[at]->Recv_bytes);
    assert(moved_pre(h, cfg, run, units, ls, ms, k, at)) by {
        reveal(moved_pre);
    }
    lemma_answered_moved_at(h, cfg, run, units, ls, ms, k, at);
}

/// The unit that took up the datagram at `at`, and no more of `taken::lemma_added` than `lemma_answered_moved_at` needs (for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_unit_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, at: int) -> (k: int)
    requires
        run_ok(h, cfg, run, units),
        1 <= at < h.len(),
        h[at] is Recv,
    ensures
        0 <= k < units.len(),
        at == run[k].hist.len(),
        at < run[k + 1].hist.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist.is_prefix_of(h),
        run[k + 1].hist.len() <= h.len(),
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
{
    let k = lemma_added(h, cfg, run, units, at);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    lemma_prefix(h, cfg, run, units, k + 1);
    assert(run[k].hist.is_prefix_of(h));
    k
}

/// ... at the unit `k` that added it (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_answered_moved_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, at: int)
    requires
        moved_pre(h, cfg, run, units, ls, ms, k, at),
    ensures
        ends_in_given(h, cfg, ms, at) || crate::blind_recv::answered_body(h, cfg, ls, at),
{
    hide(route_spec);
    assert(0 <= k < units.len() && at < h.len() && h[at] is Recv && ms == whole(run, units, ls)) by {
        reveal(moved_pre);
    }
    if route_spec(run[k].route, h[at]->Recv_bytes) is Reset {
        lemma_answered_moved_reset(h, cfg, run, units, ls, ms, k, at);
    } else if shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset {
        lemma_answered_moved_owner(h, cfg, run, units, ls, k, at);
    } else {
        lemma_answered_moved_else(h, cfg, run, units, ls, ms, k, at);
    }
}

/// ... of a datagram with a token of a connection's (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_answered_moved_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, at: int)
    requires
        moved_pre(h, cfg, run, units, ls, ms, k, at),
        route_spec(run[k].route, h[at]->Recv_bytes) is Reset,
        0 <= k < units.len(),
        at < h.len(),
    ensures
        ends_in_given(h, cfg, ms, at) || crate::blind_recv::answered_body(h, cfg, ls, at),
{
    hide(server_ok_run);
    reveal(moved_pre);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let d = h[at]->Recv_bytes;
    let c = route_spec(old.route, d)->Reset_0;
    if u is Datagram {
        assert(unit_turn(old, u));
        let (j, e) = lemma_token_taken(h, cfg, run, units, ls, k, c, d);
        crate::blind_recv::lemma_moved_token(h, cfg, ls, ms, at, j, e);
    } else {
        assert(unit_ok(old, u, new));
        lemma_starved_body(h, cfg, run, units, ls, k, at);
    }
}

/// ... of a datagram with a token that the table does not lead to (`lemma_owner_moved`).
#[verifier::spinoff_prover]
proof fn lemma_answered_moved_owner(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        moved_pre(h, cfg, run, units, ls, whole(run, units, ls), k, at),
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset,
    ensures
        ends_in_given(h, cfg, whole(run, units, ls), at),
{
    hide(server_ok_run);
    hide(route_spec);
    hide(shell_route);
    hide(run_ok);
    hide(took);
    reveal(moved_pre);
    lemma_owner_moved(h, cfg, run, units, ls, k, at);
}

/// `lemma_owner_taken`, by the whole lives.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_owner_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        crate::blind_recv::both_timed(h, ls, whole(run, units, ls)),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        at == run[k].hist.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset,
    ensures
        ends_in_given(h, cfg, whole(run, units, ls), at),
{
    hide(server_ok_run);
    let (j, e) = lemma_owner_taken(h, cfg, run, units, ls, k, at);
    crate::blind_recv::lemma_moved_token(h, cfg, ls, whole(run, units, ls), at, j, e);
}

/// The datagram that no token takes: its Version Negotiation packet, or its Stateless Reset.
#[verifier::spinoff_prover]
proof fn lemma_answered_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        !(shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset),
    ensures
        answered_ok(h, cfg, ls, at),
        crate::blind_recv::answered_body(h, cfg, ls, at),
{
    lemma_version(h, cfg, run, units, k, at);
    lemma_reset(h, cfg, run, units, ls, k, at);
    reveal(answered_ok);
}

/// A datagram whose token the table does not lead to, but a connection takes (`token_owner`): it ends in one that its life was given.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_owner_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int) -> (r: (int, int))
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        at == run[k].hist.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset,
    ensures
        ends_in_given(h, cfg, ls, at),
        ({
            let (j, e) = r;
            &&& 0 <= j < ls.len() && had_by(ls[j], at, e) && alive(h, ls, at).contains(j)
            &&& reset_ok(h, ls[j].acts.take(e), at) || held_to(h, ls[j].acts.take(e), ev_data(h[at])) && crate::moved_over::over_moved(h, cfg, ls[j],
                whole(run, units, ls)[j], e, at)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (d, from) = (ev_data(h[at]), ev_peer(h[at]));
    assert(unit_ok(old, u, run[k + 1]) && unit_turn(old, u));
    assert(u is Datagram);
    let c = token_owner(old, d, from)->0;
    assert(shell_route(old, d, from) == SpecRoute::Reset(c));
    reveal(token_owner);
    assert(first_taker(old, d, from, c));
    assert(slots_sound(old));
    lemma_given(h, cfg, run, units, ls, k, c, d.skip(d.len() - 16))
}

/// A datagram that ends in a token given is owed no answer.
proof fn lemma_answered_given(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        ends_in_given(h, cfg, ls, at),
    ensures
        answered_ok(h, cfg, ls, at),
{
    reveal(answered_ok);
}

/// A datagram that the table takes by its token ends in one that a life was given (`lemma_lift_answered`, apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_token_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, d: Seq<u8>) -> (r: (int, int))
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        route_spec(run[k].route, d) == SpecRoute::Reset(c),
        d == ev_data(h[run[k].hist.len() as int]),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Recv,
    ensures
        ends_in_given(h, cfg, ls, run[k].hist.len() as int),
        ({
            let (j, e, n) = (r.0, r.1, run[k].hist.len() as int);
            &&& 0 <= j < ls.len() && had_by(ls[j], n, e) && alive(h, ls, n).contains(j)
            &&& reset_ok(h, ls[j].acts.take(e), n) || held_to(h, ls[j].acts.take(e), ev_data(h[n])) && crate::moved_over::over_moved(h, cfg, ls[j],
                whole(run, units, ls)[j], e, n)
        }),
{
    hide(server_ok_run);
    let old = run[k];
    lemma_tokens_tied(h, cfg, run, units, k);
    lemma_reset_held(old, d, c);
    assert(d.subrange(d.len() - 16, d.len() as int) =~= d.skip(d.len() - 16));
    lemma_given(h, cfg, run, units, ls, k, c, d.skip(d.len() - 16))
}

/// A unit that took a datagram and is no datagram's, at a token route: one starved of random bytes, past the token (`shell_route`).
#[verifier::spinoff_prover]
proof fn lemma_dropped_initial(old: SpecServer, u: Unit, new: SpecServer, d: Seq<u8>, from: Addr, now: u64)
    requires
        unit_ok(old, u, new),
        took(old, u, new, d, from, now),
        !(u is Datagram),
        route_spec(old.route, d) is Reset,
    ensures
        shell_route(old, d, from) is NewInitial,
{
}

/// An Initial that may open a connection is owed neither Version Negotiation nor a Stateless Reset.
proof fn lemma_initial_unanswered(d: Seq<u8>)
    ensures
        quic::route::opens_connection(d, quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat)) ==> rfc_version_negotiation(d) is None
            && rfc_reset_dcid(d) is None,
{
}

/// Version Negotiation.
#[verifier::spinoff_prover]
proof fn lemma_version(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        !(shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset),
    ensures
        rfc_version_negotiation(ev_data(h[at])) matches Some(v) ==> at + 1 < h.len() && (h[at + 1] matches Ev::Sent { to, bytes, .. } && to
            == ev_peer(h[at]) && bytes == v),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, run[k + 1]));
    let d = ev_data(h[at]);
    if let Some(v) = rfc_version_negotiation(d) {
        assert(route_spec(old.route, d) == SpecRoute::VersionNegotiation(v));
        assert(u is Datagram);
        assert(new.hist.len() == at + 2);
        assert(new.hist.last() == h[at + 1]);
    }
}

/// A Stateless Reset.
proof fn lemma_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        !(shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset),
    ensures
        rfc_reset_dcid(ev_data(h[at])) matches Some(c) ==> ((forall|j: int| #![trigger ls[j]]
            alive(h, ls, at).contains(j) ==> !ours(h, ls[j], acts_before(ls[j], at), c) && !issued_id(h, ls[j], c)) ==> at + 1 < h.len()
            && h[at + 1] is Sent && stateless_reset(h, cfg, ls, at + 1)),
{
    if let Some(x) = rfc_reset_dcid(ev_data(h[at])) {
        if forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) ==> !ours(h, ls[j], acts_before(ls[j], at), x) && !issued_id(h, ls[j], x) {
            lemma_reset_unit(h, cfg, run, units, ls, k, at, x);
            lemma_reset_owed(h, cfg, run, units, ls, k, at, x);
        }
    }
}

/// The unit sent it, and nobody there has the ID.
#[verifier::spinoff_prover]
proof fn lemma_reset_owed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        h[at] == (Ev::Recv { now: units[k]->Datagram_now, from: units[k]->Datagram_from, bytes: units[k]->Datagram_d }),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) is Drop,
        !(shell_route(run[k], units[k]->Datagram_d, units[k]->Datagram_from) is Reset),
        unit_step(run[k], units[k], run[k + 1]),
        unit_turn(run[k], units[k]),
        rfc_reset_dcid(units[k]->Datagram_d) == Some(x),
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && stateless_reset(h, cfg, ls, at + 1),
{
    lemma_reset_left(h, cfg, run, units, k, at, x);
    lemma_unnamed(h, cfg, run, units, k, ls, x);
    lemma_reset_is(h, cfg, ls, at, x);
}

/// Its datagram, and that no connection has the ID.
proof fn lemma_reset_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        h[at] == (Ev::Recv { now: units[k]->Datagram_now, from: units[k]->Datagram_from, bytes: units[k]->Datagram_d }),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) is Drop,
        !(shell_route(run[k], units[k]->Datagram_d, units[k]->Datagram_from) is Reset),
        unit_step(run[k], units[k], run[k + 1]),
        unit_turn(run[k], units[k]),
        rfc_reset_dcid(units[k]->Datagram_d) == Some(x),
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && reset_answers(h, cfg, at + 1),
        unissued(run[k], x),
{
    lemma_led_heard(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    lemma_reset_sent(h, cfg, run[k], units[k], run[k + 1], at, x);
}

proof fn lemma_reset_is(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, x: Seq<u8>)
    requires
        reset_answers(h, cfg, at + 1),
        rfc_reset_dcid(ev_data(h[at])) == Some(x),
        forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) ==> !issued_to(h, acts_before(ls[j], at), x),
    ensures
        stateless_reset(h, cfg, ls, at + 1),
{
}

/// The unit that took it up is its datagram's, and has no connection for it.
#[verifier::spinoff_prover]
proof fn lemma_reset_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        !(shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset),
        rfc_reset_dcid(ev_data(h[at])) == Some(x),
        forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) ==> x != ls[j].odcid && !issued_id(h, ls[j], x),
    ensures
        units[k] is Datagram,
        h[at] == (Ev::Recv { now: units[k]->Datagram_now, from: units[k]->Datagram_from, bytes: units[k]->Datagram_d }),
        route_spec(run[k].route, ev_data(h[at])) is Drop,
        !(shell_route(run[k], units[k]->Datagram_d, units[k]->Datagram_from) is Reset),
        unit_step(run[k], units[k], run[k + 1]),
        unit_turn(run[k], units[k]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    lemma_reset_route(old.route, ev_data(h[at]), x);
    assert(unit_ok(old, u, run[k + 1]));
    assert(unit_turn(old, u));
    if let Some(c) = find_key(old.route.cids, x) {
        lemma_named_slot(h, cfg, run, units, ls, k, c, x);
    }
}

/// Where a datagram with a short header goes.
proof fn lemma_reset_route(t: quic::route::SpecTable, d: Seq<u8>, x: Seq<u8>)
    requires
        rfc_reset_dcid(d) == Some(x),
    ensures
        match find_key(t.cids, x) {
            Some(c) => route_spec(t, d) == SpecRoute::Existing(c),
            None => route_spec(t, d) is Reset || route_spec(t, d) is Drop,
        },
{
}

/// The unit's own part: the reset is the next event.
#[verifier::spinoff_prover]
proof fn lemma_reset_sent(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, at: int, x: Seq<u8>)
    requires
        u is Datagram,
        unit_step(old, u, new),
        unit_turn(old, u),
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        old.hist.is_prefix_of(h),
        new.hist == h.take(new.hist.len() as int),
        new.hist.len() <= h.len(),
        at == old.hist.len(),
        h[at] == (Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
        route_spec(old.route, u->Datagram_d) is Drop,
        !(shell_route(old, u->Datagram_d, u->Datagram_from) is Reset),
        rfc_reset_dcid(u->Datagram_d) == Some(x),
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && reset_answers(h, cfg, at + 1),
        unissued(old, x),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(unmatched_ok(old, d, from, now, rnd, new));
    assert(new.hist.len() == at + 2);
    assert(new.hist.last() == h[at + 1]);
    crate::lifted::lemma_lift_reset(h, cfg, old, d, from, now, rnd, at + 1);
}

/// An ID that the table takes to a slot is one of its life's.
#[verifier::spinoff_prover]
pub proof fn lemma_named_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Dropped,
        run[k].hist.is_prefix_of(h),
        find_key(run[k].route.cids, x) == Some(c),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            &&& alive(h, ls, run[k].hist.len() as int).contains(j)
            &&& 0 <= j < ls.len()
            &&& x == ls[j].odcid || issued_id(h, ls[j], x)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_ids_tied(h, cfg, run, units, k);
    assert(s.slots.contains_key(c) && quictls::api::id_known(s.slots[c].q, od_of(w, c), x)) by {
        reveal(ids_tied);
        reveal(ids_led);
    }
    lemma_slot_alive(h, cfg, run, units, ls, k, c);
    if x != od_of(w, c) {
        lemma_draw_issued(h, cfg, run, units, ls, k, c, x);
    }
}

} // verus!
