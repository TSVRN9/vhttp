//! The connection IDs the route table holds are its connections' own (docs/areas/cl-recv.md): a datagram that the table takes to
//! connection `c` names the ID that `c`'s client chose first, or one that `c` drew. And the connections admitted are slots.
//!
//! As token_table.rs has it for the reset tokens: the table moves only by a CID poll, whose `Add`s are such IDs
//! (`quictls::api::adds_known`), and by a dropped slot's removal. The first ID is the one its life goes by (`Life::odcid`).
use vstd::prelude::*;

use crate::exact::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use crate::token_table::*;
use crate::wrote::Led;
#[cfg(verus_keep_ghost)]
use quic::api::route::{route_step_apply, route_step_remove_conn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::route::{count_of, drop_conn, drop_id, find_key, keys_unique, lemma_drop_find, member};
#[cfg(verus_keep_ghost)]
use crate::units_g::routes::{lemma_find_push, lemma_member_drop, lemma_member_push};
use quic::route::{CidUpdate, ConnId, SpecRoute, SpecTable};
#[cfg(verus_keep_ghost)]
use quictls::api::{adds_known, id_known, ids_on, lemma_routed, qs_poll_cids_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::cids::initial_od;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

/// The first connection ID of slot `c`'s client.
pub open spec fn od_of(w: World, c: ConnId) -> Seq<u8> {
    w.ls[w.who[c]].odcid
}

/// The table `t` of connections `slots`: each ID leads to one that knows it, and each connection admitted is one of them.
#[verifier::opaque]
pub open spec fn ids_led(t: SpecTable, slots: Map<ConnId, SpecSlot>, od: spec_fn(ConnId) -> Seq<u8>) -> bool {
    &&& keys_unique(t.cids)
    &&& forall|x: Seq<u8>| (#[trigger] find_key(t.cids, x)) matches Some(c) ==> slots.contains_key(c) && id_known(slots[c].q, od(c), x)
    &&& forall|c: ConnId| #[trigger] member(t.conns, c) ==> slots.contains_key(c)
    &&& t.conns.no_duplicates()
}

/// So does the server's; and what a connection gives the table next is known to it.
#[verifier::opaque]
pub open spec fn ids_tied(s: SpecServer, w: World) -> bool {
    &&& ids_led(s.route, s.slots, |c: ConnId| od_of(w, c))
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> adds_known(s.slots[c].q, od_of(w, c))
}

// =====================================================================================================================
// One update
// =====================================================================================================================

pub proof fn lemma_member_in(s: Seq<ConnId>, x: ConnId)
    ensures
        member(s, x) <==> s.contains(x),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.skip(1);
        lemma_member_in(t, x);
        if s[0] != x && s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(t[i - 1] == x);
        }
        if t.contains(x) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
            assert(s[i + 1] == x);
        }
    }
}

/// `apply(c, u)` on a table whose slots know their IDs.
proof fn lemma_led_apply(a: SpecTable, b: SpecTable, c: ConnId, u: CidUpdate, ok: bool, slots: Map<ConnId, SpecSlot>, od: spec_fn(ConnId) -> Seq<u8>)
    requires
        ids_led(a, slots, od),
        route_step_apply(a, b, c, u, ok),
        slots.contains_key(c),
        u matches CidUpdate::Add(k) ==> id_known(slots[c].q, od(c), k@),
    ensures
        ids_led(b, slots, od),
{
    reveal(ids_led);
    match u {
        CidUpdate::Add(k) if ok => {
            lemma_unique_push(a.cids, k@, c);
            assert forall|x: Seq<u8>| (#[trigger] find_key(b.cids, x)) is Some implies ({
                let e = find_key(b.cids, x)->0;
                slots.contains_key(e) && id_known(slots[e].q, od(e), x)
            }) by {
                lemma_find_push(a.cids, (k@, c), x);
            }
            lemma_member_in(a.conns, c);
            assert forall|e: ConnId| #[trigger] member(b.conns, e) implies slots.contains_key(e) by {
                lemma_member_push(a.conns, c, e);
            }
        },
        CidUpdate::Remove(k) if ok => {
            lemma_unique_less(a.cids, b.cids, k@);
            assert forall|x: Seq<u8>| (#[trigger] find_key(b.cids, x)) is Some implies find_key(a.cids, x) == find_key(b.cids, x) by {
                assert(x != k@);
            }
        },
        _ => {},
    }
}

/// A CID poll's updates, applied in order.
proof fn lemma_led_chain(t0: SpecTable, c: ConnId, out: Seq<CidUpdate>, t1: SpecTable, ts: Seq<SpecTable>, oks: Seq<bool>, i: int, slots: Map<ConnId, SpecSlot>,
    od: spec_fn(ConnId) -> Seq<u8>)
    requires
        route_chain(t0, c, out, t1, ts, oks),
        ids_led(t0, slots, od),
        slots.contains_key(c),
        forall|j: int| 0 <= j < out.len() && (#[trigger] out[j]) is Add ==> id_known(slots[c].q, od(c), out[j]->Add_0@),
        0 <= i <= out.len(),
    ensures
        ids_led(ts[i], slots, od),
    decreases i,
{
    if i > 0 {
        lemma_led_chain(t0, c, out, t1, ts, oks, i - 1, slots, od);
        assert(route_step_apply(ts[i - 1], ts[i - 1 + 1], c, out[i - 1], oks[i - 1]));
        lemma_led_apply(ts[i - 1], ts[i], c, out[i - 1], oks[i - 1], slots, od);
    }
}

/// The table stays, and the slots know what they knew.
proof fn lemma_led_kept(t: SpecTable, a: Map<ConnId, SpecSlot>, b: Map<ConnId, SpecSlot>, od: spec_fn(ConnId) -> Seq<u8>, od2: spec_fn(ConnId) -> Seq<u8>)
    requires
        ids_led(t, a, od),
        forall|c: ConnId| #[trigger] a.contains_key(c) ==> b.contains_key(c) && ids_on(a[c].q, b[c].q) && od2(c) == od(c),
    ensures
        ids_led(t, b, od2),
{
    reveal(ids_led);
    reveal(ids_on);
    assert forall|x: Seq<u8>| (#[trigger] find_key(t.cids, x)) is Some implies ({
        let e = find_key(t.cids, x)->0;
        b.contains_key(e) && id_known(b[e].q, od2(e), x)
    }) by {
        let e = find_key(t.cids, x)->0;
        assert(a.contains_key(e) && id_known(a[e].q, od(e), x));
    }
}

proof fn lemma_drop_nodup(s: Seq<ConnId>, c: ConnId)
    requires
        s.no_duplicates(),
    ensures
        drop_id(s, c).no_duplicates(),
{
    crate::units_g::routes::lemma_drop_nodup(s, c);
}

/// A slot dropped, with its entries.
proof fn lemma_led_gone(t: SpecTable, t2: SpecTable, c: ConnId, a: Map<ConnId, SpecSlot>, b: Map<ConnId, SpecSlot>, od: spec_fn(ConnId) -> Seq<u8>,
    od2: spec_fn(ConnId) -> Seq<u8>)
    requires
        ids_led(t, a, od),
        route_step_remove_conn(t, t2, c),
        forall|e: ConnId| e != c && #[trigger] a.contains_key(e) ==> b.contains_key(e) && b[e] == a[e] && od2(e) == od(e),
    ensures
        ids_led(t2, b, od2),
{
    reveal(ids_led);
    lemma_unique_drop(t.cids, c);
    lemma_drop_nodup(t.conns, c);
    assert forall|x: Seq<u8>| (#[trigger] find_key(t2.cids, x)) is Some implies ({
        let e = find_key(t2.cids, x)->0;
        b.contains_key(e) && id_known(b[e].q, od2(e), x)
    }) by {
        lemma_drop_find(t.cids, c, x);
        let e = find_key(t2.cids, x)->0;
        assert(find_key(t.cids, x) == Some(e));
        assert(a.contains_key(e));
    }
    assert forall|e: ConnId| #[trigger] member(t2.conns, e) implies b.contains_key(e) by {
        lemma_member_drop(t.conns, c, e);
        assert(a.contains_key(e));
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The lives after a unit, as far as the slots go: one there before leads the life it led, and one made leads that of its datagram.
#[verifier::opaque]
pub open spec fn led_on(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) ==> od_of(w2, c) == od_of(w, c)
    &&& forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) ==> u is Datagram && od_of(w2, c) == initial_od(u->Datagram_d)->0
}

#[verifier::spinoff_prover]
pub proof fn lemma_led_on(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        unit_step(old, u, new),
        world_ok(old, r.0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
    ensures
        led_on(old, u, new, r.0, led_next(old, u, new, p, r).0),
{
    let w = r.0;
    let w2 = led_next(old, u, new, p, r).0;
    let (a, b) = (moved_next(old, u, new, w), acts_next(old, u, new, w));
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(w2.who == a.who && w2.ls.len() == a.ls.len()) by {
        reveal(led_next);
    }
    reveal(led_on);
    reveal(moved_next);
    assert forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c) implies od_of(w2, c) == od_of(w, c) by {
        assert(w.who.dom().contains(c));
        assert(w2.who[c] == w.who[c]);
        assert(life_grows(w.ls[w.who[c]], w2.ls[w.who[c]]));
    }
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) implies u is Datagram && od_of(w2, c) == initial_od(u->Datagram_d)->0 by {
        lemma_made(old, u, new, w, c);
        reveal(led_next);
    }
}

/// The life of a slot that a unit made.
proof fn lemma_made(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_step(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        u is Datagram,
        route_spec(old.route, u->Datagram_d) is NewInitial,
        c == new_slot(old, new),
{
}

/// A unit that is not the shell's own call on a slot.
#[verifier::spinoff_prover]
proof fn lemma_ids_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        ids_tied(old, w),
        table_kept(old, new),
        led_on(old, u, new, w, w2),
        forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) ==> adds_known(new.slots[c].q, initial_od(u->Datagram_d)->0),
    ensures
        ids_tied(new, w2),
{
    reveal(ids_tied);
    reveal(table_kept);
    reveal(led_on);
    let (f, g) = (|c: ConnId| od_of(w, c), |c: ConnId| od_of(w2, c));
    lemma_led_kept(old.route, old.slots, new.slots, f, g);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies adds_known(new.slots[c].q, od_of(w2, c)) by {
        if old.slots.contains_key(c) {
            reveal(ids_on);
            assert(table_same(old.slots[c].q, new.slots[c].q));
            assert(adds_known(old.slots[c].q, od_of(w, c)));
        }
    }
}

/// What a connection just made gives the table.
proof fn lemma_new_adds(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_step(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        adds_known(new.slots[c].q, initial_od(u->Datagram_d)->0),
{
    lemma_made(old, u, new, arbitrary(), c);
    if let Unit::Datagram { d, from, now, rnd } = u {
        assert(accepted(old, d, from, now, rnd, new));
        let (e, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
            new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
                && units_frame(old, new, Some(c));
        assert(e == c);
        lemma_routed(arbitrary(), new.slots[c].q, arbitrary(), d, 0, now, rand_keyed(rnd, old.cfg.reset_key), arbitrary(), ev, arbitrary(), tp, None, arbitrary());
    }
}

/// The shell's own call on a slot, or its removal.
#[verifier::spinoff_prover]
proof fn lemma_ids_slot(old: SpecServer, c: ConnId, new: SpecServer, w: World, w2: World)
    requires
        ids_tied(old, w),
        slot_step(old, c, new),
        led_on(old, Unit::Slot { c }, new, w, w2),
    ensures
        ids_tied(new, w2),
{
    reveal(ids_tied);
    reveal(led_on);
    let (f, g) = (|c: ConnId| od_of(w, c), |c: ConnId| od_of(w2, c));
    if !new.slots.contains_key(c) {
        lemma_led_gone(old.route, new.route, c, old.slots, new.slots, f, g);
        return;
    }
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    assert(ids_on(a, b)) by {
        if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route) {
            let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route);
            lemma_poll_known(a, b, out, g(c));
        } else {
            lemma_table_same(a, b, arbitrary(), 0, 0, arbitrary(), arbitrary(), arbitrary(), arbitrary(), None, arbitrary());
        }
    }
    assert forall|e: ConnId| #[trigger] old.slots.contains_key(e) implies new.slots.contains_key(e) && ids_on(old.slots[e].q, new.slots[e].q) && g(e) == f(e) by {
        if e != c {
            reveal(ids_on);
        }
    }
    lemma_led_kept(old.route, old.slots, new.slots, f, g);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(old.route, c, out, new.route);
        let (ts, oks) = choose|ts: Seq<SpecTable>, oks: Seq<bool>| #[trigger] route_chain(old.route, c, out, new.route, ts, oks);
        assert(adds_known(a, f(c)));
        lemma_poll_known(a, b, out, f(c));
        lemma_led_chain(old.route, c, out, new.route, ts, oks, out.len() as int, new.slots, g);
    }
    assert forall|e: ConnId| #[trigger] new.slots.contains_key(e) implies adds_known(new.slots[e].q, od_of(w2, e)) by {
        assert(old.slots.contains_key(e));
        assert(adds_known(old.slots[e].q, od_of(w, e)));
        reveal(ids_on);
    }
}

/// The IDs a poll gives the table are known.
proof fn lemma_poll_known(a: SpecQuicServer, b: SpecQuicServer, out: Seq<CidUpdate>, od: Seq<u8>)
    requires
        qs_poll_cids_step(a, b, out),
    ensures
        ids_on(a, b),
        adds_known(a, od) ==> forall|j: int| 0 <= j < out.len() && (#[trigger] out[j]) is Add ==> id_known(b, od, out[j]->Add_0@),
{
    lemma_routed(a, b, out, arbitrary(), 0, 0, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), None, arbitrary());
    if adds_known(a, od) {
        let l = quictls::cids::qlog(a);
        assert forall|j: int| 0 <= j < out.len() && (#[trigger] out[j]) is Add implies id_known(b, od, out[j]->Add_0@) by {
            reveal(ids_on);
            assert(j < l.len());
            assert(out[j] == l[j]);
            assert(id_known(a, od, l[j]->Add_0@));
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_ids_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        ids_tied(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(ids_tied);
        reveal(ids_led);
    } else {
        lemma_ids_tied(h, cfg, run, units, k - 1);
        crate::credit::lemma_step_of(h, cfg, run, units, k - 1);
        reveal(crate::credit::step_of);
        let (old, u, new, r) = (run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1));
        lemma_ids_next(old, u, new, place_of(run, units, k - 1), r);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ids_next(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        unit_step(old, u, new),
        world_ok(old, r.0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        ids_tied(old, r.0),
    ensures
        ids_tied(new, led_next(old, u, new, p, r).0),
{
    let w2 = led_next(old, u, new, p, r).0;
    lemma_led_on(old, u, new, p, r);
    if let Unit::Slot { c } = u {
        lemma_ids_slot(old, c, new, r.0, w2);
    } else {
        lemma_unit_kept(old, u, new);
        assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) implies adds_known(new.slots[c].q, initial_od(u->Datagram_d)->0) by {
            lemma_new_adds(old, u, new, c);
        }
        lemma_ids_unit(old, u, new, r.0, w2);
    }
}

} // verus!
