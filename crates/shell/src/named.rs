//! Which connection IDs a life has given its client, read from the acts it did before an event, are among the draws of the connection
//! that leads it at that event. So an ID that no connection there issued (`theorem::unissued`) names no life: what `master.rs` asks of
//! a datagram answered without a connection (`names_given`, `stateless_reset`), from what the run says of it (docs/areas/cl-lift.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::draws::*;
#[cfg(verus_keep_ghost)]
use crate::drawn::{lemma_sent_drawn, slots_drawn};
use crate::exact::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::conn::packet_drawn;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::drawn::draws_of;

verus! {

// =====================================================================================================================
// What an act gives
// =====================================================================================================================

/// Packet `p` gives the client the connection ID `c`: its long header carries it, or a NEW_CONNECTION_ID frame.
pub open spec fn gives(p: SpecOutPacket, c: Seq<u8>) -> bool {
    ||| !(p.kind is OneRtt) && p.scid == c
    ||| exists|n: int| 0 <= n < p.frames.len() && ((#[trigger] p.frames[n]) matches SpecFrame::NewConnectionId { cid, .. } && cid == c)
}

/// Act `x` is a datagram that gives it.
pub open spec fn act_gives(x: Act, c: Seq<u8>) -> bool {
    x matches Act::Sent { ps, .. } && exists|k: int| 0 <= k < ps.len() && gives(#[trigger] ps[k], c)
}

/// One of the acts `a` gives it.
pub open spec fn some_gives(a: Seq<Act>, c: Seq<u8>) -> bool {
    exists|m: int| 0 <= m < a.len() && act_gives(#[trigger] a[m], c)
}

/// A frame of a datagram is one of its packets'.
proof fn lemma_frame_packet(now: u64, to: Addr, ps: Seq<SpecOutPacket>, i: int, c: Seq<u8>)
    requires
        0 <= i < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[i].f matches SpecFrame::NewConnectionId { cid, .. } && cid == c,
    ensures
        exists|k: int| 0 <= k < ps.len() && gives(#[trigger] ps[k], c),
    decreases ps.len(),
{
    let p = ps.drop_last();
    let n = frames_of(now, to, p).len() as int;
    if i < n {
        lemma_frame_packet(now, to, p, i, c);
        let k = choose|k: int| 0 <= k < p.len() && gives(#[trigger] p[k], c);
        assert(ps[k] == p[k]);
    } else {
        let q = ps[ps.len() - 1];
        assert(q.frames[i - n] == frames_of(now, to, ps)[i].f);
        assert(gives(q, c));
    }
}

/// A frame sent is one of a datagram act's.
proof fn lemma_frame_act(h: Seq<Ev>, a: Seq<Act>, i: int, c: Seq<u8>)
    requires
        0 <= i < frames_out(h, a).len(),
        frames_out(h, a)[i].f matches SpecFrame::NewConnectionId { cid, .. } && cid == c,
    ensures
        some_gives(a, c),
    decreases a.len(),
{
    let p = a.drop_last();
    let n = frames_out(h, p).len() as int;
    if i < n {
        lemma_frame_act(h, p, i, c);
        let m = choose|m: int| 0 <= m < p.len() && act_gives(#[trigger] p[m], c);
        assert(a[m] == p[m]);
    } else {
        let x = a[a.len() - 1];
        if let Act::Sent { at, ps, .. } = x {
            lemma_frame_packet(ev_now(h[at]), ev_peer(h[at]), ps, i - n, c);
            assert(act_gives(x, c));
        }
    }
}

/// What the master calls given is in one of the acts.
pub proof fn lemma_issued_gives(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>)
    ensures
        issued_to(h, a, c) ==> some_gives(a, c),
        given_in_use(h, a, c) ==> some_gives(a, c),
{
    if exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c;
        assert(gives(a[i]->Sent_ps[j], c));
        assert(act_gives(a[i], c));
    } else if exists|i: int| 0 <= i < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[i]).f matches SpecFrame::NewConnectionId {
        cid,
        ..
    } && cid == c) {
        let i = choose|i: int| 0 <= i < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[i]).f matches SpecFrame::NewConnectionId {
            cid,
            ..
        } && cid == c);
        lemma_frame_act(h, a, i, c);
    }
}

// =====================================================================================================================
// The IDs a life gave are its connection's draws
// =====================================================================================================================

/// Every ID that the life of a connection there gave its client is one the connection drew.
#[verifier::opaque]
pub open spec fn drawn_for(s: SpecServer, w: World) -> bool {
    forall|c: ConnId, i: int, x: Seq<u8>| #![trigger act_gives(w.ls[w.who[c]].acts[i], x), w.who.contains_key(c)]
        w.who.contains_key(c) && 0 <= i < w.ls[w.who[c]].acts.len() && act_gives(w.ls[w.who[c]].acts[i], x) ==> draws_of(s.slots[c].q).contains(x)
}

/// From view `s` on, whose lives are `a`, the lives `b` came to: the datagrams and the lives added are later than its history.
#[verifier::opaque]
pub open spec fn later(n: int, a: Seq<Life>, b: Seq<Life>) -> bool {
    &&& grows(a, b)
    &&& forall|j: int, i: int| #![trigger b[j].acts[i]]
        0 <= j < b.len() && (if j < a.len() { a[j].acts.len() } else { 0 }) <= i < b[j].acts.len() ==> (b[j].acts[i] matches Act::Sent { at, .. } ==> n <= at)
    &&& forall|j: int| a.len() <= j < b.len() ==> n <= born(#[trigger] b[j]) && b[j].acts.len() > 0
}

/// What a packet drawn for a connection gives is one of its draws.
proof fn lemma_packet_draws(g: Seq<Seq<u8>>, p: SpecOutPacket, x: Seq<u8>)
    requires
        packet_drawn(g, p),
        g.len() > 0,
        gives(p, x),
    ensures
        g.contains(x),
{
    if !(p.kind is OneRtt) && p.scid == x {
        assert(g[0] == x);
    } else {
        let n = choose|n: int| 0 <= n < p.frames.len() && ((#[trigger] p.frames[n]) matches SpecFrame::NewConnectionId { cid, .. } && cid == x);
        assert(quic::conn::frame_drawn(g, p.frames[n]));
        assert(g[p.frames[n]->NewConnectionId_seq as int] == x);
    }
}

/// A datagram logged in a unit gives draws of its connection.
#[verifier::spinoff_prover]
proof fn lemma_logged_draws(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, m: int, at: int, ps: Seq<SpecOutPacket>, x: Seq<u8>)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        u is Transmit || logs_same(old, new),
        logged_since(old, new, c, m, at, ps),
        exists|k: int| 0 <= k < ps.len() && gives(#[trigger] ps[k], x),
    ensures
        draws_of(old.slots[c].q).contains(x),
{
    if let Unit::Transmit { slot, now } = u {
        lemma_sent_drawn(old, slot, now, new);
        assert(units_frame(old, new, Some(slot)));
        assert(slot == c);
        let k = choose|k: int| 0 <= k < ps.len() && gives(#[trigger] ps[k], x);
        assert(packet_drawn(draws_of(old.slots[c].q), sent_log(new.slots[c].q)[m][k]));
        assert(crate::drawn::conn_drawn(old.hist, old.slots[c].q));
        lemma_packet_draws(draws_of(old.slots[c].q), ps[k], x);
    }
}

/// A connection keeps its draws.
proof fn lemma_draws_kept(old: SpecServer, new: SpecServer, e: Option<ConnId>, off: (spec_fn(int) -> int, (int, int)), c: ConnId, x: Seq<u8>)
    requires
        unit_issued(old, new, e, off),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        draws_of(old.slots[c].q).contains(x),
    ensures
        draws_of(new.slots[c].q).contains(x),
{
    reveal(issued_more);
    let i = choose|i: int| 0 <= i < draws_of(old.slots[c].q).len() && draws_of(old.slots[c].q)[i] == x;
    assert(draws_of(new.slots[c].q)[i] == x);
}

/// One unit keeps `drawn_for`.
#[verifier::spinoff_prover]
proof fn lemma_drawn_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, at: (int, int))
    requires
        drawn_for(old, w),
        unit_ok(old, u, new),
        draws(u) ==> drew_at(old.hist, u, at),
        old.hist.is_prefix_of(new.hist),
        slots_drawn(old),
        world_ok(old, w),
        world_ok(new, w2),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
    ensures
        drawn_for(new, w2),
{
    reveal(drawn_for);
    let (e, off) = lemma_unit_issued(old, u, new, at);
    assert forall|c: ConnId, i: int, x: Seq<u8>| #![trigger act_gives(w2.ls[w2.who[c]].acts[i], x), w2.who.contains_key(c)]
        w2.who.contains_key(c) && 0 <= i < w2.ls[w2.who[c]].acts.len() && act_gives(w2.ls[w2.who[c]].acts[i], x) implies draws_of(new.slots[c].q).contains(x) by {
        lemma_act_draws(old, u, new, w, w2, c, i, x);
        assert(new.slots.dom().contains(c));
        lemma_draws_kept(old, new, e, off, c, x);
    }
}

/// What an act of the life that slot `c` leads gives was drawn before the unit.
#[verifier::spinoff_prover]
proof fn lemma_act_draws(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, i: int, x: Seq<u8>)
    requires
        drawn_for(old, w),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        slots_drawn(old),
        world_ok(old, w),
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        w2.who.contains_key(c),
        0 <= i < w2.ls[w2.who[c]].acts.len(),
        act_gives(w2.ls[w2.who[c]].acts[i], x),
    ensures
        old.slots.contains_key(c),
        draws_of(old.slots[c].q).contains(x),
{
    let j = w2.who[c];
    let y = w2.ls[j].acts[i];
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        reveal(drawn_for);
        assert(life_grows(w.ls[j], w2.ls[j]));
        assert(w.ls[j].acts[i] == y) by {
            assert(w.ls[j].acts[i] == w2.ls[j].acts.take(w.ls[j].acts.len() as int)[i]);
        }
        lemma_same_leader(old, new, w, w2, c);
        assert(act_gives(w.ls[w.who[c]].acts[i], x));
        assert(old.slots.dom().contains(c));
    } else if let Act::Sent { at: b, ps, .. } = y {
        let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(old, new, d, m, b, ps) && w2.who.contains_key(d) && w2.who[d] == j;
        assert(d == c);
        lemma_logged_draws(old, u, new, c, m, b, ps, x);
    }
}

/// A slot that leads a life there was led it before.
proof fn lemma_same_leader(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        w2.who.contains_key(c),
        w2.who[c] < w.ls.len(),
    ensures
        w.who.contains_key(c) && w.who[c] == w2.who[c],
{
    let j = w2.who[c];
    if !w.who.contains_key(c) {
        assert(begun_as(old, w2.ls[j]));
        assert(ticks_ok(old.hist, w.ls[j]));
        assert(life_grows(w.ls[j], w2.ls[j]));
        assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
        assert(born(w.ls[j]) == old.hist.len());
    }
}

/// A life that a unit added is led by the slot it made, so it began with the unit's datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_new_born(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        world_ok(old, r.0),
        sends_new(old, new, r.0, led_next(old, u, new, at, r).0),
        r.0.ls.len() <= j < led_next(old, u, new, at, r).0.ls.len(),
    ensures
        begun_as(old, led_next(old, u, new, at, r).0.ls[j]),
{
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(moved_next);
    let w = r.0;
    let w2 = led_next(old, u, new, at, r).0;
    if let Unit::Datagram { .. } = u {
        let c = new_slot(old, new);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(w.who.contains_key(c) ==> w.who[c] < w.ls.len());
    }
}

/// One unit keeps `later`.
#[verifier::spinoff_prover]
proof fn lemma_later_unit(n: int, a: Seq<Life>, old: SpecServer, new: SpecServer, w: World, w2: World)
    requires
        later(n, a, w.ls),
        n <= old.hist.len(),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        forall|j: int| w.ls.len() <= j < w2.ls.len() ==> begun_as(old, #[trigger] w2.ls[j]),
    ensures
        later(n, a, w2.ls),
{
    reveal(later);
    lemma_grows_trans(a, w.ls, w2.ls);
    assert forall|j: int, i: int| #![trigger w2.ls[j].acts[i]]
        0 <= j < w2.ls.len() && (if j < a.len() { a[j].acts.len() } else { 0 }) <= i < w2.ls[j].acts.len() implies (w2.ls[j].acts[i] matches Act::Sent { at, .. } ==> n
        <= at) by {
        if j < w.ls.len() && i < w.ls[j].acts.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[i] == w.ls[j].acts[i]);
        }
    }
    assert forall|j: int| a.len() <= j < w2.ls.len() implies n <= born(#[trigger] w2.ls[j]) && w2.ls[j].acts.len() > 0 by {
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(n <= born(w.ls[j]));
            assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
        }
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// ... from one view to the next (split from `lemma_drawn_for` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_drawn_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        drawn_for(run[k], led_of(run, units, k).0),
    ensures
        drawn_for(run[k + 1], led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    lemma_drawn_unit(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, place_of(run, units, k));
}

/// The IDs that the lives gave are draws, at every view.
#[verifier::spinoff_prover]
pub proof fn lemma_drawn_for(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        drawn_for(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(drawn_for);
    } else {
        lemma_drawn_for(h, cfg, run, units, k - 1);
        lemma_drawn_next(h, cfg, run, units, k - 1);
    }
}

/// One unit keeps `later`, said of the lives the step fn gives.
#[verifier::spinoff_prover]
proof fn lemma_later_led(n: int, a: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led)
    requires
        later(n, a, r.0.ls),
        n <= old.hist.len(),
        world_ok(old, r.0),
        grows(r.0.ls, led_next(old, u, new, at, r).0.ls),
        sends_new(old, new, r.0, led_next(old, u, new, at, r).0),
    ensures
        later(n, a, led_next(old, u, new, at, r).0.ls),
{
    let w2 = led_next(old, u, new, at, r).0;
    assert forall|j: int| r.0.ls.len() <= j < w2.ls.len() implies begun_as(old, #[trigger] w2.ls[j]) by {
        lemma_new_born(old, u, new, at, r, j);
    }
    lemma_later_unit(n, a, old, new, r.0, w2);
}

/// ... from view `k` to the next (split from `lemma_later`, which went over the rlimit on one seed of five).
#[verifier::spinoff_prover]
proof fn lemma_later_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, a: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        later(n, a, led_of(run, units, k).0.ls),
        n <= run[k].hist.len(),
    ensures
        later(n, a, led_of(run, units, k + 1).0.ls),
        run[k].hist.len() <= run[k + 1].hist.len(),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    lemma_later_led(n, a, run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k));
}

/// The lives of view `k` came from those of view `k0`.
#[verifier::spinoff_prover]
pub proof fn lemma_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k0 <= k <= units.len(),
    ensures
        later(run[k0].hist.len() as int, led_of(run, units, k0).0.ls, led_of(run, units, k).0.ls),
        run[k0].hist.len() <= run[k].hist.len(),
    decreases k,
{
    hide(server_ok_run);
    let (n, a) = (run[k0].hist.len() as int, led_of(run, units, k0).0.ls);
    if k == k0 {
        assert(later(n, a, a)) by {
            reveal(later);
            lemma_grows_refl(a);
        }
    } else {
        lemma_later(h, cfg, run, units, k0, k - 1);
        lemma_later_next(h, cfg, run, units, n, a, k - 1);
    }
}

/// Life `l` of the end, there and not gone when the history had `n` events, was one of view `s`'s, led by a connection of its.
#[verifier::spinoff_prover]
pub proof fn lemma_there(s: SpecServer, w: World, h: Seq<Ev>, ls: Seq<Life>, j: int)
    requires
        world_ok(s, w),
        later(s.hist.len() as int, w.ls, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < s.hist.len(),
        !gone_by(ls[j], s.hist.len() as int),
    ensures
        j < w.ls.len(),
        !over(w.ls[j]),
        life_grows(w.ls[j], ls[j]),
        led(w, j),
{
    reveal(later);
    let n = s.hist.len() as int;
    let (l, m) = (w.ls[j], ls[j]);
    assert(j < w.ls.len());
    assert(life_grows(l, m));
    assert(ticks_ok(s.hist, l));
    let e = l.acts.len() - 1;
    assert(m.acts.take(l.acts.len() as int)[e] == l.acts[e]);
    if over(l) {
        assert(m.acts[e] is Gone);
        assert(e == m.acts.len() - 1);
        assert(gone_in(s.hist, l.acts.drop_last(), l.acts.last()->Gone_at));
        assert(gone_by(m, n));
    }
    assert(over(w.ls[j]) || led(w, j));
}

/// The connection that leads life `j` does not have the ID `x`.
pub open spec fn unheld(s: SpecServer, w: World, j: int, x: Seq<u8>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j ==> !holds_id(s.slots[c].q, x)
}

/// No connection does.
pub proof fn lemma_unheld(s: SpecServer, w: World, j: int, x: Seq<u8>)
    requires
        world_ok(s, w),
        unissued(s, x),
    ensures
        unheld(s, w, j, x),
{
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j implies !holds_id(s.slots[c].q, x) by {
        assert(s.slots.dom().contains(c));
        assert(s.slots.contains_key(c));
    }
}

/// An act of such a life before event `n` gives no ID that is none of the draws there.
#[verifier::spinoff_prover]
proof fn lemma_act_unnamed(s: SpecServer, w: World, h: Seq<Ev>, ls: Seq<Life>, j: int, i: int, x: Seq<u8>)
    requires
        world_ok(s, w),
        drawn_for(s, w),
        later(s.hist.len() as int, w.ls, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < s.hist.len(),
        !gone_by(ls[j], s.hist.len() as int),
        unheld(s, w, j, x),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, .. } ==> at < s.hist.len(),
    ensures
        !act_gives(ls[j].acts[i], x),
{
    lemma_there(s, w, h, ls, j);
    if act_gives(ls[j].acts[i], x) {
        let l = w.ls[j];
        assert(i < l.acts.len()) by {
            reveal(later);
        }
        assert(ls[j].acts.take(l.acts.len() as int)[i] == l.acts[i]);
        let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
        reveal(drawn_for);
        assert(act_gives(w.ls[w.who[c]].acts[i], x));
        assert(s.slots.dom().contains(c));
        assert(s.slots.contains_key(c));
        assert(draws_of(s.slots[c].q).contains(x));
    }
}

/// So the acts before event `n` do not.
#[verifier::spinoff_prover]
proof fn lemma_before_unnamed(s: SpecServer, w: World, h: Seq<Ev>, ls: Seq<Life>, j: int, x: Seq<u8>)
    requires
        world_ok(s, w),
        drawn_for(s, w),
        later(s.hist.len() as int, w.ls, ls),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < s.hist.len(),
        !gone_by(ls[j], s.hist.len() as int),
        unheld(s, w, j, x),
    ensures
        !issued_to(h, acts_before(ls[j], s.hist.len() as int), x),
{
    let n = s.hist.len() as int;
    let a = acts_before(ls[j], n);
    lemma_issued_gives(h, a, x);
    if some_gives(a, x) {
        let m = choose|m: int| 0 <= m < a.len() && act_gives(#[trigger] a[m], x);
        let f = |y: Act| before(y, n);
        ls[j].acts.lemma_filter_contains_rev(f, a[m]);
        ls[j].acts.filter_lemma(f);
        assert(f(a[m]));
        assert(ls[j].acts.contains(a[m]));
        let i = choose|i: int| 0 <= i < ls[j].acts.len() && ls[j].acts[i] == a[m];
        lemma_act_unnamed(s, w, h, ls, j, i, x);
    }
}

/// Nor do those before the last clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_tick_unnamed(s: SpecServer, w: World, h: Seq<Ev>, ls: Seq<Life>, j: int, t: int, x: Seq<u8>)
    requires
        world_ok(s, w),
        drawn_for(s, w),
        later(s.hist.len() as int, w.ls, ls),
        s.hist.is_prefix_of(h),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        born(ls[j]) < s.hist.len(),
        !gone_by(ls[j], s.hist.len() as int),
        unheld(s, w, j, x),
        t < s.hist.len(),
    ensures
        until_tick(ls[j], t) matches Some(a) ==> !given_in_use(h, a, x),
{
    if let Some(a) = until_tick(ls[j], t) {
        let m = ls[j];
        let e = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
        assert(a == m.acts.take(e));
        lemma_there(s, w, h, ls, j);
        let l = w.ls[j];
        assert(ticks_ok(s.hist, l) && owns(s.hist, w.owner, l, j));
        assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
        assert(s.hist[t] == h[t]);
        assert(ticked(l, t));
        let e2 = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: t });
        assert(m.acts.take(l.acts.len() as int)[e2] == l.acts[e2]);
        assert(e == e2);
        lemma_issued_gives(h, a, x);
        if some_gives(a, x) {
            let i = choose|i: int| 0 <= i < a.len() && act_gives(#[trigger] a[i], x);
            assert(m.acts.take(l.acts.len() as int)[i] == l.acts[i]);
            if let Act::Sent { at, .. } = l.acts[i] {
                assert(takes(l.acts[i], at));
            }
            lemma_act_unnamed(s, w, h, ls, j, i, x);
        }
    }
}

/// The last clock read before an event that is none is earlier.
pub proof fn lemma_tick_before(h: Seq<Ev>, at: int)
    requires
        at > 0,
    ensures
        tick_of(h, at) <= at,
        !(h[at] is Clock) ==> tick_of(h, at) < at,
    decreases at,
{
    if at > 1 {
        lemma_tick_before(h, at - 1);
    } else {
        assert(tick_of(h, 0) == 0);
    }
}

/// A connection ID that no connection of view `k` issued names none of the lives, when the history was that view's.
#[verifier::spinoff_prover]
pub proof fn lemma_unnamed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, ls: Seq<Life>, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        unissued(run[k], x),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> !names_given(h, #[trigger] ls[j], run[k].hist.len() as int, x),
        forall|j: int| #![trigger ls[j]] alive(h, ls, run[k].hist.len() as int).contains(j) ==> !issued_to(
            h,
            acts_before(ls[j], run[k].hist.len() as int),
            x,
        ),
{
    hide(server_ok_run);
    reveal(lives_are);
    let s = run[k];
    let w = led_of(run, units, k).0;
    let n = s.hist.len() as int;
    lemma_led_step(h, cfg, run, units, k);
    lemma_drawn_for(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k, units.len() as int);
    lemma_tick_before(h, n);
    let t = tick_of(h, n);
    assert forall|j: int| 0 <= j < ls.len() && born(ls[j]) < n && !gone_by(#[trigger] ls[j], n) implies !issued_to(h, acts_before(ls[j], n), x) && (until_tick(
        ls[j],
        t,
    ) matches Some(a) ==> !given_in_use(h, a, x)) by {
        lemma_unheld(s, w, j, x);
        lemma_before_unnamed(s, w, h, ls, j, x);
        lemma_tick_unnamed(s, w, h, ls, j, t, x);
    }
    assert forall|j: int| 0 <= j < ls.len() implies !names_given(h, #[trigger] ls[j], n, x) by {
        if let Some(a) = until_tick(ls[j], t) {
            let e = choose|i: int| 0 <= i < ls[j].acts.len() && ls[j].acts[i] == (Act::Tick { at: t });
            assert(ls[j].acts[e] == (Act::Tick { at: t }));
            assert(born(ls[j]) < t);
        }
    }
}

} // verus!
