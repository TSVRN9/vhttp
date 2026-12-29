//! Every open connection's life says what its recovery decided and counted (`home_lasting::linked`), whatever path its client is on; and so no
//! datagram of any life sends stream data again once recovery took in its acknowledgment (`all_hushed`; RFC 9000 §13.3, §3.3). `home_lasting`
//! has the same of a client that stayed at one address, beside what else it says of such a one. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::fits_run::{lemma_alone, lemma_low_born, lemma_open_polled, lemma_polls_low, lemma_still_low, lemma_unflown, lemma_unit_unsent, lemma_weave_first};
use crate::home_ack::apart_all;
use crate::home_cc::*;
use crate::home_end::{lemma_ends_start, lemma_put_all_sent, lemma_transmit_acts, lemma_transmit_ends};
use crate::home_full::lemma_apart_first;
use crate::hushed::*;
use crate::home_lasting::*;
use crate::plain::{all_plain, lemma_plain_upto};
use crate::home_rtt::{lemma_cfg_upto, lemma_next_pathed, lemma_same_who, lemma_seen_at, tps_as};
use crate::home_tally::lemma_home_tally;
use crate::home_unit::seen_at;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, Flown};
use crate::pathed::{lemma_last_opened, lemma_pathed_strip, lemma_turned_last, lemma_turned_strip, on_road, pathed, road, turned};
use crate::recs::{all_close, closes_from};
use crate::wrote::lemma_led_heard;
use crate::recovered::Rec;
use crate::home_pto::lemma_view_in;
use crate::strip::{is_rec, lemma_blind, starts, strip};
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::{leader, lemma_led_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::{poll_act, polls_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
use crate::recs::tied;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::sents;
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{sents as sents_of, LdAct, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_held::{low_ok, sends_low};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{elic, flying, in_flight};
#[cfg(verus_keep_ghost)]
use quic::frame::spec_frame_type;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
#[cfg(verus_keep_ghost)]
use quic::rec_frames::{desc_spec, descs};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_caught::all_low;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// A `Path` act is nothing to it
// =====================================================================================================================

/// `x` says nothing of what recovery decided or counted.
pub open spec fn bare_act(x: Act) -> bool {
    !(x is Acked || x is Lost || x is Counted || x is Persist)
}

/// One act that says nothing, after the first `i`: each question of `linked` has the same answer.
proof fn lemma_turned_same(a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(turned(a, i, to), k, pn) == is_acked(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(turned(a, i, to), k, pn) == is_lost(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(turned(a, i, to), k, pn) == is_counted(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] est_of(turned(a, i, to), k, pn) == est_of(a, k, pn),
    decreases a.len() - i,
{
    let b = turned(a, i, to);
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(b =~= a.push(Act::Path { to }));
        assert(b.drop_last() =~= a);
    } else {
        lemma_turned_same(a.drop_last(), i, to);
        assert(b.drop_last() =~= turned(a.drop_last(), i, to));
        assert(b.last() == a.last());
    }
    let d = b.drop_last();
    let y = b.last();
    assert forall|k: PacketKind, pn: u64| #[trigger] est_of(turned(a, i, to), k, pn) == est_of(a, k, pn) by {
        if i == a.len() {
            assert(b.drop_last() =~= a);
        } else {
            let c = a.drop_last();
            assert(b.drop_last() == turned(c, i, to));
            assert(is_lost(turned(c, i, to), k, pn) == is_lost(c, k, pn));
            assert(est_of(turned(c, i, to), k, pn) == est_of(c, k, pn));
        }
    }
    assert(b =~= d.push(y));
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == (is_acked(d, k, pn) || (y matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn)) by {
        lemma_has_push(d, y, k, pn);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) == (is_lost(d, k, pn) || (y matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)) by {
        lemma_has_push(d, y, k, pn);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) == (is_counted(d, k, pn) || (y matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn)) by {
        lemma_has_push(d, y, k, pn);
    }
    if i < a.len() {
        let c = a.drop_last();
        assert(a =~= c.push(a.last()));
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) == (is_acked(c, k, pn) || (a.last() matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn)) by {
            lemma_has_push(c, a.last(), k, pn);
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(a, k, pn) == (is_lost(c, k, pn) || (a.last() matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)) by {
            lemma_has_push(c, a.last(), k, pn);
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(a, k, pn) == (is_counted(c, k, pn) || (a.last() matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn)) by {
            lemma_has_push(c, a.last(), k, pn);
        }
    }
}

proof fn lemma_has_push(d: Seq<Act>, y: Act, k: PacketKind, pn: u64)
    ensures
        is_acked(d.push(y), k, pn) == (is_acked(d, k, pn) || (y matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn)),
        is_lost(d.push(y), k, pn) == (is_lost(d, k, pn) || (y matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)),
        is_counted(d.push(y), k, pn) == (is_counted(d, k, pn) || (y matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn)),
{
    let b = d.push(y);
    assert(b[d.len() as int] == y);
    assert forall|i: int| 0 <= i < d.len() implies b[i] == #[trigger] d[i] by {}
}

proof fn lemma_linked_turned(a: Seq<Act>, r: LdRun, j: int, i: int, to: Addr)
    requires
        linked(a, r, j),
        0 <= i <= a.len(),
    ensures
        linked(turned(a, i, to), r, j),
{
    let b = turned(a, i, to);
    lemma_turned_same(a, i, to);
    reveal(linked);
    assert(known(b, r, j)) by {
        reveal(known);
    }
    assert(tallied(b, r, j)) by {
        reveal(tallied);
        assert(begun_counted(b, r.at(j).v));
        assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Persist implies exists|v: int| v < j && #[trigger] shown_by(b, r, n, v) by {
            let n0 = if n < i { n } else { n - 1 };
            assert(n != i && a[n0] == b[n]);
            let v = choose|v: int| v < j && #[trigger] shown_by(a, r, n0, v);
            if n < i {
                assert(b.take(n) =~= a.take(n0));
            } else {
                assert(b.take(n) =~= turned(a.take(n0), i, to));
                lemma_turned_same(a.take(n0), i, to);
            }
            assert(shown_by(b, r, n, v));
        }
    }
}

// =====================================================================================================================
// A unit's acts, woven
// =====================================================================================================================

/// The acts `b` with `xs` and recovery's steps woven in are linked to where the history ends.
proof fn lemma_linked_weaving(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        linked(b, r, o),
        b.len() == 0 ==> n_sent(r, o) == 0,
        forall|v: int| 0 <= v < xs.len() ==> !is_rec(#[trigger] xs[v]),
        0 <= n <= xs.len(),
    ensures
        linked(weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n)),
        b.len() > 0 || n > 0 ==> weave(r, m, tx, o, b, xs, n).len() > 0,
        b.len() == 0 && n == 0 ==> weave(r, m, tx, o, b, xs, n).len() == 0 && n_sent(r, stop(r, tx, o, xs, n)) == 0,
    decreases n,
{
    let j = stop(r, tx, o, xs, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let (a, i) = if n == 0 {
        (b, o)
    } else {
        lemma_linked_weaving(h, r, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        let w = weave(r, m, tx, o, b, xs, n - 1);
        let y = xs[n - 1];
        let i = stop(r, tx, o, xs, n - 1);
        assert(!is_rec(y));
        let ys = seq![moved(w, y)];
        let a = put(w, y);
        assert(a =~= w + ys);
        assert(bare_act(ys[0]));
        lemma_linked_more(w, ys, r, i);
        (a, i)
    };
    assert(linked(a, r, i));
    if a.len() == 0 {
        assert(n == 0 && b.len() == 0);
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(b =~= Seq::<Act>::empty());
        assert(flights(h, Seq::<Act>::empty()).len() == 0);
        lemma_linked_none(r, j);
        assert(a =~= Seq::<Act>::empty());
    } else {
        lemma_linked_steps(a, r, i, j, m);
    }
}

/// A unit's acts, woven: linked to the whole history; and where there are none, nothing was sent.
proof fn lemma_linked_woven(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        linked(b, r, o),
        b.len() == 0 ==> n_sent(r, o) == 0,
        forall|v: int| 0 <= v < xs.len() ==> !is_rec(#[trigger] xs[v]),
        all_low(r),
    ensures
        linked_slot(woven(r, m, tx, o, b, xs), r),
{
    let n = xs.len() as int;
    let l = r.steps.len() as int;
    lemma_linked_weaving(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let w = weave(r, m, tx, o, b, xs, n);
    let z = woven(r, m, tx, o, b, xs);
    reveal(linked_slot);
    if w.len() == 0 {
        assert(z =~= Seq::<Act>::empty());
        assert(xs =~= Seq::<Act>::empty());
        assert(b =~= Seq::<Act>::empty());
        assert(flights(h, Seq::<Act>::empty()).len() == 0);
        assert(r.steps.take(l) =~= r.steps);
        assert(n_sent(r, l) == 0);
        lemma_linked_none(r, l);
    } else {
        lemma_linked_steps(w, r, stop(r, tx, o, xs, n), l, m);
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The connection of an open slot has a history that its life's acts `a` say.
#[verifier::opaque]
pub open spec fn linked_slot(a: Seq<Act>, r: LdRun) -> bool {
    &&& linked(a, r, r.steps.len() as int)
    &&& a.len() == 0 ==> n_sent(r, r.steps.len() as int) == 0
    &&& all_low(r)
}

#[verifier::opaque]
pub open spec fn linked_at(s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> linked_slot(fs[w.who[c]], s.slots[c].q.h3s.conn.ld)
}

/// The packets below 1-RTT stay those of CRYPTO alone.
#[verifier::spinoff_prover]
proof fn lemma_low_on_unit(
    h: Seq<Ev>,
    cfg: SpecConfig,
    old: SpecServer,
    u: Unit,
    new: SpecServer,
    w: World,
    w2: World,
    fs: Seq<Seq<Act>>,
    c: ConnId,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    i: int,
)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        old == run[i] && u == units[i] && new == run[i + 1],
        w == led_of(run, units, i).0 && w2 == led_of(run, units, i + 1).0 && fs == whole_of(run, units, i),
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        all_low(old.slots[c].q.h3s.conn.ld),
    ensures
        all_low(new.slots[c].q.h3s.conn.ld),
{
    hide(server_ok_run);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    let (e, r, j) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, w.who[c]);
    if u is Transmit && u->Transmit_slot == c {
        lemma_open_polled(h, cfg, run, units, i, c);
        lemma_polls_low(e, r);
    } else {
        if u is Transmit {
            lemma_transmit_acts(h, cfg, run, units, i, j);
            assert(world_ok(old, w)) by {
                reveal(unit_at);
            }
            lemma_alone(old, w, u->Transmit_slot, c);
        }
        let n = w.ls[j].acts.len() as int;
        let xs = w2.ls[j].acts.skip(n);
        lemma_unit_unsent(h, cfg, run, units, i, j, n);
        lemma_unflown(h, xs);
        lemma_open_starts(h, old, u, new, w, w2, fs, c);
        assert(wholes(w.ls, fs)) by {
            reveal(seen_at);
        }
        lemma_whole_flights(h, w.ls, fs, j);
        let o = e.steps.len() as int;
        assert(r.steps.take(o) =~= e.steps) by {
            reveal(LdRun::grew);
        }
        assert(n_sent(r, o) == flights(h, fs[j]).len());
        lemma_still_low(h, e, r, u is Transmit, fs[j], xs, new.slots[c].addrs);
    }
}

/// What a unit's steps start from: the history as far as it had gone is linked to the acts there were.
#[verifier::spinoff_prover]
proof fn lemma_linked_base(
    h: Seq<Ev>,
    cfg: SpecConfig,
    old: SpecServer,
    u: Unit,
    new: SpecServer,
    w: World,
    w2: World,
    fs: Seq<Seq<Act>>,
    c: ConnId,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    i: int,
    b: Seq<Act>,
    o: int,
)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        old == run[i] && u == units[i] && new == run[i + 1],
        w == led_of(run, units, i).0 && w2 == led_of(run, units, i + 1).0 && fs == whole_of(run, units, i),
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        linked_at(old, w, fs),
        w2.who.contains_key(c),
        w.who.contains_key(c) || !old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        b == (if w2.who[c] < w.ls.len() { fs[w2.who[c]] } else { Seq::empty() }),
        w.who.contains_key(c) || w2.who[c] >= w.ls.len(),
        o == (if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 }),
    ensures
        linked(b, new.slots[c].q.h3s.conn.ld, o),
        b.len() == 0 ==> n_sent(new.slots[c].q.h3s.conn.ld, o) == 0,
        all_low(new.slots[c].q.h3s.conn.ld),
{
    hide(server_ok_run);
    let r = new.slots[c].q.h3s.conn.ld;
    if w.who.contains_key(c) {
        lemma_same_who(h, old, u, new, w, w2, c);
        lemma_unit_before(h, old, u, new, w, w2, c);
        let e = old.slots[c].q.h3s.conn.ld;
        assert(linked_slot(b, e)) by {
            reveal(linked_at);
        }
        reveal(linked_slot);
        lemma_linked_on(b, e, r);
        assert(r.steps.take(o) =~= e.steps.take(o)) by {
            reveal(LdRun::grew);
        }
        lemma_low_on_unit(h, cfg, old, u, new, w, w2, fs, c, run, units, i);
    } else {
        let none = r.steps.take(0);
        assert(none.len() == 0);
        assert(sents(none).len() == 0) by {
            reveal_with_fuel(sents, 2);
        }
        lemma_linked_none(r, 0);
        lemma_low_born(h, cfg, run, units, i, c);
    }
}

/// A datagram or a wakeup keeps it.
#[verifier::spinoff_prover]
proof fn lemma_linked_unit(
    h: Seq<Ev>,
    cfg: SpecConfig,
    old: SpecServer,
    u: Unit,
    new: SpecServer,
    w: World,
    w2: World,
    fs: Seq<Seq<Act>>,
    c: ConnId,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    i: int,
)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        old == run[i] && u == units[i] && new == run[i + 1],
        w == led_of(run, units, i).0 && w2 == led_of(run, units, i + 1).0 && fs == whole_of(run, units, i),
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        linked_at(old, w, fs),
        all_plain(w2.ls),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        linked_slot(whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld),
{
    hide(server_ok_run);
    let (j, r, m) = (w2.who[c], new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let xs = w2.ls[j].acts.skip(n);
    assert(world_ok(new, w2) && 0 <= j < w2.ls.len() && (w.who.contains_key(c) || j >= w.ls.len() && !old.slots.contains_key(c))) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        if !w.who.contains_key(c) {
            assert(!old.slots.dom().contains(c));
        }
    }
    assert(judged_at(h, old, w, fs) && wholes(w.ls, fs)) by {
        reveal(seen_at);
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_unit_acts(h, old, u, new, w, w2, j);
    assert(0 <= n <= w2.ls[j].acts.len() && xs.len() == w2.ls[j].acts.len() - n) by {
        if j < w.ls.len() {
            lemma_unit_grew(h, old, u, new, w, w2, j);
        }
    }
    assert forall|v: int| 0 <= v < xs.len() implies !is_rec(#[trigger] xs[v]) by {
        assert(plain_acts(w2.ls[j].acts)) by {
            reveal(all_plain);
        }
        reveal(plain_acts);
        assert(xs[v] == w2.ls[j].acts[n + v]);
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_linked_base(h, cfg, old, u, new, w, w2, fs, c, run, units, i, b, o);
    lemma_linked_woven(h, r, u is Transmit, o, b, xs, m);
    let a = woven(r, m, u is Transmit, o, b, xs);
    if on_road(old, new, c) {
        let g = pathed(new.hist, a, b.len() as int, road(old, c), road(new, c));
        lemma_linked_pathed(new.hist, a, b.len() as int, road(old, c), road(new, c), r);
    }
}

proof fn lemma_linked_pathed(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr, r: LdRun)
    requires
        0 <= n,
        linked_slot(a, r),
    ensures
        linked_slot(pathed(h, a, n, from, to), r),
{
    reveal(pathed);
    reveal(linked_slot);
    lemma_last_opened(a, n);
    let i = crate::pathed::last_opened(a, n);
    if i > 0 && crate::pathed::went(h, a, n, from) != to {
        lemma_linked_turned(a, r, r.steps.len() as int, i, to);
        lemma_turned_last(a, i, to);
    }
}

/// At view `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_linked_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        linked_at(run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(run[0].slots.dom() =~= Set::empty()) by {
            reveal(server_ok_run);
        }
        lemma_cfg_upto(h, cfg, run, units, 0);
        lemma_seen_at(h, cfg, run, units, 0);
        reveal(linked_at);
        assert forall|c: ConnId| !(#[trigger] led_of(run, units, 0).0.who.contains_key(c)) by {}
    } else {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_led_step(h, cfg, run, units, i);
        lemma_linked_upto(h, cfg, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        lemma_plain_upto(h, cfg, run, units, k);
        let (old, u, new) = (run[i], units[i], run[k]);
        let fs = whole_of(run, units, i);
        reveal(linked_at);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies linked_slot(
            whole_of(run, units, k)[w2.who[c]],
            new.slots[c].q.h3s.conn.ld,
        ) by {
            lemma_linked_unit(h, cfg, old, u, new, w, w2, fs, c, run, units, i);
        }
    }
}

// =====================================================================================================================
// What was sent
// =====================================================================================================================

/// Each frame of a stream sent is in a 1-RTT packet (RFC 9000 §12.4).
pub open spec fn streams_late(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < frames_out(h, a).len() && stream_of((#[trigger] frames_out(h, a)[i]).f) is Some ==> frames_out(h, a)[i].k is OneRtt
}

/// Recovery has counted each 1-RTT packet the client has acknowledged, and only those carry frames of streams.
pub open spec fn settled(h: Seq<Ev>, a: Seq<Act>) -> bool {
    &&& forall|pn: u64| #[trigger] is_acked(a, PacketKind::OneRtt, pn) ==> is_counted(a, PacketKind::OneRtt, pn)
    &&& streams_late(h, a)
}

/// So each acknowledgment of each stream was taken in.
pub proof fn lemma_settled_counts(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        settled(h, a),
    ensures
        crate::cut_let::counted_on(h, a, id),
{
    reveal(crate::cut_let::counted_on);
    let fo = frames_out(h, a);
    assert forall|i: int| 0 <= i < fo.len() && stream_of((#[trigger] fo[i]).f) == Some(id) && is_acked(a, fo[i].k, fo[i].pn) implies is_counted(a, fo[i].k, fo[i].pn) by {
        assert(fo[i].k is OneRtt);
    }
}

proof fn lemma_sent_step(s: Seq<LdStep>, z: int) -> (t: int)
    requires
        0 <= z < sents_of(s).len(),
    ensures
        0 <= t < s.len(),
        s[t].act matches LdAct::Sent { k, r, .. } && sents_of(s)[z] == (k, r),
    decreases s.len(),
{
    reveal_with_fuel(sents_of, 2);
    assert(s.len() > 0);
    let d = s.drop_last();
    if z < sents_of(d).len() {
        let t = lemma_sent_step(d, z);
        assert(d[t] == s[t]);
        t
    } else {
        s.len() - 1
    }
}

proof fn lemma_in_dgram(now: u64, to: Addr, ps: Seq<SpecOutPacket>, i: int) -> (o: (int, int))
    requires
        0 <= i < frames_of(now, to, ps).len(),
    ensures
        0 <= o.0 < ps.len() && 0 <= o.1 < ps[o.0].frames.len(),
        frames_of(now, to, ps)[i].k == ps[o.0].kind,
        frames_of(now, to, ps)[i].f == ps[o.0].frames[o.1],
    decreases ps.len(),
{
    let d = ps.drop_last();
    if i < frames_of(now, to, d).len() {
        let (j, y) = lemma_in_dgram(now, to, d, i);
        assert(d[j] == ps[j]);
        (j, y)
    } else {
        (ps.len() - 1, i - frames_of(now, to, d).len())
    }
}

proof fn lemma_flies(ps: Seq<SpecOutPacket>, j: int) -> (z: int)
    requires
        0 <= j < ps.len(),
        in_flight(ps[j]),
    ensures
        0 <= z < flying(ps).len(),
        flying(ps)[z] == ps[j],
    decreases ps.len(),
{
    let d = ps.drop_last();
    if j == ps.len() - 1 {
        flying(d).len() as int
    } else {
        assert(d[j] == ps[j]);
        lemma_flies(d, j)
    }
}

proof fn lemma_described(fs: Seq<SpecFrame>, y: int) -> (z: int)
    requires
        0 <= y < fs.len(),
        desc_spec(fs[y]) is Some,
    ensures
        0 <= z < descs(fs).len(),
        descs(fs)[z] == desc_spec(fs[y])->0,
    decreases fs.len(),
{
    let d = fs.drop_last();
    if y == fs.len() - 1 {
        descs(d).len() as int
    } else {
        assert(d[y] == fs[y]);
        lemma_described(d, y)
    }
}

/// Recovery's records below 1-RTT are of CRYPTO alone, and each packet in flight is one of them.
#[verifier::spinoff_prover]
proof fn lemma_streams_late(h: Seq<Ev>, r: LdRun, a: Seq<Act>, rest: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        all_low(r),
        tied(sents_of(r.steps), flights(h, a) + rest, m),
    ensures
        streams_late(h, a),
    decreases a.len(),
{
    if a.len() > 0 {
        let d = a.drop_last();
        match a.last() {
            Act::Sent { at, ps, .. } => {
                let fl = flown(h[at], ps);
                assert(flights(h, a) + rest =~= flights(h, d) + (fl + rest));
                lemma_streams_late(h, r, d, fl + rest, m);
                let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
                let fo = frames_out(h, a);
                assert forall|i: int| 0 <= i < fo.len() && stream_of((#[trigger] fo[i]).f) is Some implies fo[i].k is OneRtt by {
                    let n = frames_out(h, d).len() as int;
                    if i < n {
                        assert(fo[i] == frames_out(h, d)[i]);
                    } else {
                        assert(fo[i] == frames_of(now, to, ps)[i - n]);
                        let (j, y) = lemma_in_dgram(now, to, ps, i - n);
                        let p = ps[j];
                        assert(elic(p)) by {
                            if let SpecFrame::Stream { offset, fin, .. } = p.frames[y] {
                                quic::frame::lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
                            }
                            assert(ack_eliciting(spec_frame_type(p.frames[y])));
                        }
                        let z = lemma_flies(ps, j);
                        let q = flights(h, d).len() + z;
                        let all = flights(h, a) + rest;
                        assert(all[q] == fl[z]);
                        reveal(tied);
                        let x = sents_of(r.steps)[q];
                        assert(recorded(x, all[q], m));
                        assert(x.0 == p.kind && x.1.frames == descs(p.frames));
                        if !(p.kind is OneRtt) {
                            let t = lemma_sent_step(r.steps, q);
                            reveal(all_low);
                            assert(sends_low(r.steps[t].act));
                            let w = lemma_described(p.frames, y);
                            assert(low_ok(x.1));
                            assert(x.1.frames[w] is Crypto);
                        }
                    }
                }
            },
            _ => {
                assert(flights(h, a) =~= flights(h, d));
                lemma_streams_late(h, r, d, rest, m);
                assert(frames_out(h, a) =~= frames_out(h, d));
            },
        }
    }
}

/// So each frame of a stream is in a 1-RTT packet, in a transmit's history too.
proof fn lemma_late_at(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, v: int, f: Seq<Act>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        all_low(r),
        0 <= v <= xs.len(),
        flights(h, f) == flights(h, b) + flights(h, xs.take(v)),
    ensures
        streams_late(h, f),
{
    crate::judged_run::lemma_flights_cat(h, xs.take(v), xs.skip(v));
    assert(xs.take(v) + xs.skip(v) =~= xs);
    assert(flights(h, f) + flights(h, xs.skip(v)) =~= flights(h, b) + flights(h, xs));
    reveal(starts_at);
    lemma_streams_late(h, r, f, flights(h, xs.skip(v)), m);
}

/// A datagram of `ps` sent after `a` says nothing again, and unless it only closes, `a` is settled.
pub open spec fn calm(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    hushed(h, a, ps) && (!all_close(ps) ==> settled(h, a))
}

/// No datagram of the acts says again what recovery had taken in the acknowledgment of, when it was sent.
#[verifier::opaque]
pub open spec fn sent_hushed(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Sent ==> calm(h, a.take(n), a[n]->Sent_ps)
}

/// Acts that acknowledge nothing keep it.
proof fn lemma_settled_on(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>)
    requires
        settled(h, b),
        streams_late(h, a),
        b.len() <= a.len(),
        a.take(b.len() as int) =~= b,
        forall|x: int| b.len() <= x < a.len() ==> !((#[trigger] a[x]) is Acked),
    ensures
        settled(h, a),
{
    let one = PacketKind::OneRtt;
    assert forall|pn: u64| #[trigger] is_acked(a, one, pn) implies is_counted(a, one, pn) by {
        let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Acked { k, pn: n, .. } && k == one && n == pn);
        assert(a.take(b.len() as int).len() == b.len());
        assert(b[x] == a[x]);
        assert(is_acked(b, one, pn));
        let y = choose|y: int| 0 <= y < b.len() && ((#[trigger] b[y]) matches Act::Counted { k, pn: n, .. } && k == one && n == pn);
        assert(a.take(b.len() as int)[y] == a[y]);
    }
}

/// A poll's steps acknowledge nothing.
proof fn lemma_polls_unacked(r: LdRun, m: Map<PathId, Addr>, o: int, i: int, j: int)
    requires
        polls_on(r, o),
        o <= i <= j <= r.steps.len(),
        0 <= o,
    ensures
        forall|x: int| 0 <= x < run_acts(r, m, i, j).len() ==> !((#[trigger] run_acts(r, m, i, j)[x]) is Acked),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_polls_unacked(r, m, o, i, j - 1);
        reveal(polls_on);
        assert(poll_act(r.steps[j - 1].act));
        let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m);
        let st = r.at(j - 1);
        if r.steps[j - 1].act is Pump && st.v.backlog.len() > 0 {
            let q = st.v.backlog[0];
            crate::home_cc::lemma_persist_kind(r.steps[j - 1].to.v, q, r.steps[j - 1].act->Pump_mad, m, q.records.len() as int);
        }
        assert forall|x: int| 0 <= x < ys.len() implies !((#[trigger] ys[x]) is Acked) by {}
        let xs = run_acts(r, m, i, j - 1);
        assert forall|x: int| 0 <= x < (xs + ys).len() implies !((#[trigger] (xs + ys)[x]) is Acked) by {
            if x < xs.len() {
                assert((xs + ys)[x] == xs[x]);
            } else {
                assert((xs + ys)[x] == ys[x - xs.len()]);
            }
        }
    }
}

/// What a transmit weaves from a settled history is settled.
proof fn lemma_settled_weave(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        polls_on(r, o),
        b.len() > 0,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        0 <= n <= xs.len(),
    ensures
        ({
            let a = weave(r, m, true, o, b, xs, n);
            &&& b.len() <= a.len()
            &&& a.take(b.len() as int) =~= b
            &&& forall|x: int| b.len() <= x < a.len() ==> !((#[trigger] a[x]) is Acked)
        }),
    decreases n,
{
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(0 <= o) by {
        reveal(starts_at);
    }
    let a = weave(r, m, true, o, b, xs, n);
    if n == 0 {
        let i = stop(r, true, o, xs, 0);
        lemma_polls_unacked(r, m, o, o, i);
        let ys = run_acts(r, m, o, i);
        assert(a == b + ys);
        assert forall|x: int| b.len() <= x < a.len() implies !((#[trigger] a[x]) is Acked) by {
            assert(a[x] == ys[x - b.len()]);
        }
    } else {
        lemma_settled_weave(h, r, m, o, b, xs, n - 1);
        lemma_far(h, r, true, o, b, xs, m, n - 1);
        let w = weave(r, m, true, o, b, xs, n - 1);
        let y = xs[n - 1];
        assert(y is Sent);
        let z = put(w, y);
        assert(z =~= w.push(y));
        let (i, j) = (stop(r, true, o, xs, n - 1), stop(r, true, o, xs, n));
        lemma_polls_unacked(r, m, o, i, j);
        let ys = run_acts(r, m, i, j);
        assert(a == z + ys);
        assert forall|x: int| b.len() <= x < a.len() implies !((#[trigger] a[x]) is Acked) by {
            if x < w.len() {
                assert(a[x] == w[x]);
            } else if x == w.len() {
                assert(a[x] == y);
            } else {
                assert(a[x] == ys[x - z.len()]);
            }
        }
        assert(a.take(b.len() as int) =~= w.take(b.len() as int));
    }
}

/// An open connection's history is settled when it transmits: no acknowledged packet waits in its queue.
#[verifier::spinoff_prover]
proof fn lemma_settled_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, b: Seq<Act>, r: LdRun)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(r),
        r.grew(run[i].slots[c].q.h3s.conn.ld),
        linked(b, r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int),
        streams_late(h, b),
    ensures
        settled(h, b),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    let e = run[i].slots[c].q.h3s.conn.ld;
    assert(tps_as(w, w.ls));
    lemma_home_tally(h, cfg, w.ls, run, units, i, c);
    assert(e.now_state().v.space_gen[2] == 0) by {
        let j = w.who[c];
        assert(!discarded(h, cfg, w.ls[j], whole_of(run, units, i)[j], PacketKind::OneRtt));
        reveal(given_up);
    }
    assert(unit_turn(run[i], units[i])) by {
        reveal(server_ok_run);
    }
    let o = e.steps.len() as int;
    assert(r.at(o) == e.now_state() && o <= r.steps.len()) by {
        reveal(LdRun::grew);
        assert(r.steps.subrange(0, o) == e.steps);
        if o > 0 {
            assert(r.steps.subrange(0, o)[o - 1] == r.steps[o - 1]);
        }
    }
    assert forall|pn: u64| #[trigger] is_acked(b, PacketKind::OneRtt, pn) implies is_counted(b, PacketKind::OneRtt, pn) by {
        lemma_acked_counted(b, r, o, pn);
    }
}

proof fn lemma_hushed_push(h: Seq<Ev>, a: Seq<Act>, y: Act)
    requires
        sent_hushed(h, a),
        y is Sent ==> calm(h, a, y->Sent_ps),
    ensures
        sent_hushed(h, a.push(y)),
{
    reveal(sent_hushed);
    let b = a.push(y);
    assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Sent implies calm(h, b.take(n), b[n]->Sent_ps) by {
        if n < a.len() {
            assert(b.take(n) =~= a.take(n));
            assert(b[n] == a[n]);
        } else {
            assert(b.take(n) =~= a);
        }
    }
}

/// Recovery's acts send nothing.
proof fn lemma_hushed_recs(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        sent_hushed(h, a),
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]),
    ensures
        sent_hushed(h, a + ys),
        sent_hushed(h, join(a, ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies is_rec(#[trigger] zs[v]) by {
            assert(zs[v] == ys[v]);
        }
        lemma_hushed_recs(h, a, zs);
        let y = ys[ys.len() - 1];
        assert(is_rec(y));
        lemma_hushed_push(h, a + zs, y);
        assert(a + ys =~= (a + zs).push(y));
    }
}

proof fn lemma_hushed_put(h: Seq<Ev>, a: Seq<Act>, y: Act)
    requires
        sent_hushed(h, a),
        y is Sent ==> calm(h, a, y->Sent_ps),
    ensures
        sent_hushed(h, put(a, y)),
{
    if !is_rec(y) {
        lemma_hushed_push(h, a, moved(a, y));
    }
}

proof fn lemma_hushed_weave(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        sent_hushed(h, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Sent ==> calm(h, weave(r, m, tx, o, b, xs, v), xs[v]->Sent_ps),
    ensures
        sent_hushed(h, weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        lemma_steps_rec(r, m, o, stop(r, tx, o, xs, 0));
        lemma_hushed_recs(h, b, run_acts(r, m, o, stop(r, tx, o, xs, 0)));
    } else {
        lemma_hushed_weave(h, r, m, tx, o, b, xs, n - 1);
        let a = weave(r, m, tx, o, b, xs, n - 1);
        assert(xs[n - 1] is Sent ==> calm(h, a, xs[n - 1]->Sent_ps));
        lemma_hushed_put(h, a, xs[n - 1]);
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        lemma_steps_rec(r, m, i, j);
        lemma_hushed_recs(h, put(a, xs[n - 1]), run_acts(r, m, i, j));
    }
}

proof fn lemma_hushed_woven(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        sent_hushed(h, b),
        forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Sent ==> calm(h, weave(r, m, tx, o, b, xs, v), xs[v]->Sent_ps),
    ensures
        sent_hushed(h, woven(r, m, tx, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_hushed_weave(h, r, m, tx, o, b, xs, n);
    let (i, j) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    lemma_steps_rec(r, m, i, j);
    lemma_hushed_recs(h, weave(r, m, tx, o, b, xs, n), run_acts(r, m, i, j));
}

proof fn lemma_hushed_puts(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>)
    requires
        sent_hushed(h, b),
        forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Sent),
    ensures
        sent_hushed(h, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies !((#[trigger] ys[v]) is Sent) by {
            assert(ys[v] == xs[v]);
        }
        lemma_hushed_puts(h, b, ys);
        assert(!(xs[xs.len() - 1] is Sent));
        lemma_hushed_put(h, put_all(b, ys), xs.last());
    }
}

/// The acts, then datagrams that each say nothing again after those before it.
proof fn lemma_hushed_sends(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        sent_hushed(h, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && calm(h, b + xs.take(v), xs[v]->Sent_ps),
    ensures
        sent_hushed(h, b + xs.take(n)),
    decreases n,
{
    if n == 0 {
        assert(b + xs.take(0) =~= b);
    } else {
        lemma_hushed_sends(h, b, xs, n - 1);
        assert(xs[n - 1] is Sent);
        lemma_hushed_push(h, b + xs.take(n - 1), xs[n - 1]);
        assert(b + xs.take(n) =~= (b + xs.take(n - 1)).push(xs[n - 1]));
    }
}

/// A `Path` act sends nothing and takes in nothing.
proof fn lemma_turned_says(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        0 <= i <= a.len(),
        starts(a),
        starts(turned(a, i, to)),
        calm(h, a, ps),
    ensures
        calm(h, turned(a, i, to), ps),
{
    let b = turned(a, i, to);
    lemma_turned_same(a, i, to);
    lemma_turned_strip(a, i, to);
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert(frames_out(h, b) == frames_out(h, a));
    assert forall|carries: spec_fn(Fr) -> bool| #[trigger] told_them(h, b, carries) == told_them(h, a, carries) by {
        let fs = frames_out(h, a);
        assert forall|k: int| 0 <= k < fs.len() implies is_acked(b, (#[trigger] fs[k]).k, fs[k].pn) == is_acked(a, fs[k].k, fs[k].pn) && is_counted(b, fs[k].k, fs[k].pn) == is_counted(
            a,
            fs[k].k,
            fs[k].pn,
        ) by {}
    }
    if !all_close(ps) {
        assert(streams_late(h, b)) by {
            assert(frames_out(h, b) == frames_out(h, a));
        }
        assert forall|pn: u64| #[trigger] is_acked(b, PacketKind::OneRtt, pn) implies is_counted(b, PacketKind::OneRtt, pn) by {
            assert(is_acked(a, PacketKind::OneRtt, pn));
        }
    }
    reveal(hushed);
    assert forall|p: int, q: int| 0 <= p < ps.len() && 0 <= q < ps[p].frames.len() implies says_new(h, b, #[trigger] ps[p].frames[q]) by {
        let g = ps[p].frames[q];
        assert(says_new(h, a, g));
        if g is Stream {
            assert(told_first(h, b, g) == told_first(h, a, g));
        }
        if let SpecFrame::ResetStream { stream_id, final_size, .. } = g {
            reveal(through_told);
            assert(through_told(h, b, stream_id, final_size as nat) == through_told(h, a, stream_id, final_size as nat)) by {
                assert forall|o: nat| #[trigger] byte_told(h, b, stream_id, o) == byte_told(h, a, stream_id, o) by {
                    let carries = |x: Fr| holds_byte(x, stream_id, o);
                    assert(told_them(h, b, carries) == told_them(h, a, carries));
                }
                assert forall|o: nat| #[trigger] byte_told(h, a, stream_id, o) == byte_told(h, b, stream_id, o) by {
                    assert(byte_told(h, b, stream_id, o) == byte_told(h, a, stream_id, o));
                }
                assert(told_them(h, b, |x: Fr| cuts(x, stream_id)) == told_them(h, a, |x: Fr| cuts(x, stream_id)));
                assert(told_them(h, b, |x: Fr| ends(x, stream_id)) == told_them(h, a, |x: Fr| ends(x, stream_id)));
            }
        }
    }
}

proof fn lemma_hushed_pathed(h: Seq<Ev>, th: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        0 <= n,
        starts(a),
        sent_hushed(h, a),
    ensures
        sent_hushed(h, pathed(th, a, n, from, to)),
{
    reveal(pathed);
    lemma_last_opened(a, n);
    let i = crate::pathed::last_opened(a, n);
    if i > 0 && crate::pathed::went(th, a, n, from) != to {
        let b = turned(a, i, to);
        lemma_turned_last(a, i, to);
        assert(b.len() == a.len() + 1);
        reveal(sent_hushed);
        assert forall|v: int| 0 <= v < b.len() && (#[trigger] b[v]) is Sent implies calm(h, b.take(v), b[v]->Sent_ps) by {
            if v < i {
                assert(b.take(v) =~= a.take(v));
                assert(b[v] == a[v]);
            } else {
                assert(v > i);
                let u = v - 1;
                assert(b[v] == a[u]);
                let c = a.take(u);
                assert(b.take(v) =~= turned(c, i, to));
                assert(c[0] == a[0]);
                assert(turned(c, i, to)[0] == a[0]);
                lemma_turned_says(h, c, i, to, a[u]->Sent_ps);
            }
        }
    }
}

/// What unit `i` does to life `j`: the datagrams it sends there, and which slot leads the life after it.
#[verifier::spinoff_prover]
proof fn lemma_life_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, n: int) -> (sends: bool)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        n == (if j < led_of(run, units, i).0.ls.len() { led_of(run, units, i).0.ls[j].acts.len() as int } else { 0 }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let xs = w2.ls[j].acts.skip(n);
            &&& (!sends ==> (forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Sent)))
            &&& (sends ==> (forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent))
            &&& sends == (units[i] is Transmit && w.who[units[i]->Transmit_slot] == j)
            &&& (sends ==> {
                &&& units[i] is Transmit
                &&& w.who.contains_key(units[i]->Transmit_slot) && w2.who.contains_key(units[i]->Transmit_slot)
                &&& w.who[units[i]->Transmit_slot] == j && j < w.ls.len()
                &&& led(w2, j) && leader(w2, j) == units[i]->Transmit_slot
            })
            &&& (led(w2, j) ==> w2.who.contains_key(leader(w2, j)) && w2.who[leader(w2, j)] == j)
            &&& sends == (units[i] is Transmit && w.who[units[i]->Transmit_slot] == j)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    let sends = u is Transmit && w.who[u->Transmit_slot] == j;
    if !sends {
        lemma_unit_unsent(h, cfg, run, units, i, j, n);
    }
    if u is Transmit {
        lemma_transmit_acts(h, cfg, run, units, i, j);
        assert(world_ok(old, w)) by {
            reveal(unit_at);
        }
        if sends {
            let c = u->Transmit_slot;
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            assert(led(w2, j));
            assert(0 <= j < w.ls.len());
            lemma_unit_grew(h, old, u, new, w, w2, j);
            lemma_same_slot(old, w, c, leader(w2, j), w2);
            assert forall|v: int| 0 <= v < w2.ls[j].acts.skip(n).len() implies (#[trigger] w2.ls[j].acts.skip(n)[v]) is Sent by {
                assert(w2.ls[j].acts.skip(n)[v] == w2.ls[j].acts[n + v]);
            }
        }
    }
    sends
}

/// Unit `i` keeps it of life `j`.
#[verifier::spinoff_prover]
proof fn lemma_hushed_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        j < led_of(run, units, i).0.ls.len() ==> sent_hushed(h, whole_of(run, units, i)[j]),
    ensures
        sent_hushed(h, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs, gs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i), whole_of(run, units, i + 1));
    let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
    let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    let xs = w2.ls[j].acts.skip(n);
    assert(sent_hushed(h, b)) by {
        reveal(sent_hushed);
    }
    let sends = lemma_life_facts(h, cfg, run, units, i, j, n);
    assert(gs == whole_next(old, u, new, w, w2, fs)) by {
        lemma_whole_step(run, units, i);
    }
    lemma_next_one(old, u, new, w, w2, fs, j);
    if !led(w2, j) {
        lemma_hushed_puts(h, b, xs);
    } else {
        let c = leader(w2, j);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        if !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) {
            assert(gs[j] == whole_one(old, u, new, c, b, xs));
            if sends {
                assert(j < w.ls.len() && w.who.contains_key(c) && w.who[c] == j);
                lemma_hushed_closed(h, cfg, run, units, i, c);
                assert(sent_hushed(h, whole_one(old, u, new, c, b, xs)));
            } else {
                // Another slot's unit, or none: it ends no connection of `c`'s.
                assert(!(u matches Unit::Transmit { slot, .. } && slot == c && ending_unit(old, new, c))) by {
                    if u matches Unit::Transmit { slot, .. } && slot == c && ending_unit(old, new, c) {
                        lemma_unit_at(h, cfg, run, units, i);
                        assert(w.who.contains_key(c)) by {
                            reveal(unit_at);
                            assert(old.slots.dom().contains(c));
                        }
                        lemma_same_who(h, old, u, new, w, w2, c);
                        assert(w.who[c] == j);
                        assert(sends);
                    }
                }
                lemma_hushed_puts(h, b, xs);
                assert(sent_hushed(h, whole_one(old, u, new, c, b, xs)));
            }
        } else {
            lemma_hushed_open(h, cfg, run, units, i, c, sends, b, n);
        }
    }
}

/// A slot whose connection a unit ends has its life before and after.
#[verifier::spinoff_prover]
proof fn lemma_ending_leads(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ending_unit(run[i], run[i + 1], c),
        led_of(run, units, i + 1).0.who.contains_key(c),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    assert(old.slots.contains_key(c) && w.who.contains_key(c)) by {
        reveal(ending_unit);
        reveal(unit_at);
        assert(old.slots.dom().contains(c));
        assert(world_ok(old, w));
        assert(w.who.dom().contains(c));
    }
    lemma_same_who(h, old, u, new, w, w2, c);
}

/// What a unit makes of life `j`.
proof fn lemma_next_one(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        0 <= j < w2.ls.len(),
    ensures
        ({
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let xs = w2.ls[j].acts.skip(n);
            whole_next(old, u, new, w, w2, fs)[j] == if led(w2, j) { whole_one(old, u, new, leader(w2, j), b, xs) } else { put_all(b, xs) }
        }),
{
    reveal(whole_next);
}

proof fn lemma_same_slot(s: SpecServer, w: World, d: ConnId, c: ConnId, w2: World)
    requires
        world_ok(s, w),
        w.who.contains_key(d),
        w2.who == w.who,
        w2.who.contains_key(c),
        w2.who[c] == w.who[d],
    ensures
        c == d,
{
}

proof fn lemma_whole_step(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i < units.len(),
    ensures
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
{
}

/// ... of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_hushed_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, sends: bool, b: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        sends ==> (units[i] matches Unit::Transmit { slot, .. } && slot == c && led_of(run, units, i).0.who.contains_key(c)),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w2.who[c];
            let xs = w2.ls[j].acts.skip(n);
            &&& 0 <= j < w2.ls.len()
            &&& b == (if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() })
            &&& n == (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 })
            &&& sent_hushed(h, b)
            &&& (!sends ==> (forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Sent)))
            &&& (sends ==> (forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent))
            &&& led(w2, j) && leader(w2, j) == c
        }),
    ensures
        sent_hushed(h, whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs, gs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i), whole_of(run, units, i + 1));
    let j = w2.who[c];
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let xs = w2.ls[j].acts.skip(n);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i + 1);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i + 1);
    assert(judged_at(h, old, w, fs) && wholes(w.ls, fs) && wholes(w2.ls, gs)) by {
        reveal(seen_at);
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    let a = woven(r, m, u is Transmit, o, b, xs);
    assert(gs == whole_next(old, u, new, w, w2, fs)) by {
        lemma_whole_step(run, units, i);
    }
    assert(gs[j] == if on_road(old, new, c) { pathed(new.hist, a, b.len() as int, road(old, c), road(new, c)) } else { a }) by {
        reveal(whole_next);
    }
    assert(starts(gs[j])) by {
        reveal(wholes);
    }
    lemma_woven_strip(r, m, u is Transmit, o, b, xs);
    if sends {
        lemma_same_who(h, old, u, new, w, w2, c);
        lemma_hushed_sent(h, cfg, run, units, i, c, b, n);
        lemma_hushed_each(h, r, o, b, xs, m);
    }
    if !sends {
        assert forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Sent implies calm(h, weave(r, m, u is Transmit, o, b, xs, v), xs[v]->Sent_ps) by {
            assert(!(xs[v] is Sent));
        }
    }
    lemma_hushed_woven(h, r, m, u is Transmit, o, b, xs);
    if on_road(old, new, c) {
        assert(starts(a)) by {
            assert(w.who.contains_key(c)) by {
                reveal(unit_at);
                assert(old.slots.dom().contains(c));
            }
            lemma_same_who(h, old, u, new, w, w2, c);
            reveal(wholes);
        }
        lemma_hushed_pathed(h, new.hist, a, b.len() as int, road(old, c), road(new, c));
    }
}

/// What a transmit of an open connection sends says nothing again.
#[verifier::spinoff_prover]
proof fn lemma_hushed_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, b: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w2.who[c];
            let xs = w2.ls[j].acts.skip(n);
            &&& 0 <= j < w.ls.len() && j < w2.ls.len()
            &&& led(w2, j) && leader(w2, j) == c
            &&& b == whole_of(run, units, i)[j]
            &&& n == w.ls[j].acts.len()
            &&& (forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent)
        }),
    ensures
        ({
            let (old, new) = (run[i], run[i + 1]);
            let w2 = led_of(run, units, i + 1).0;
            let j = w2.who[c];
            let (r, m, o) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, old.slots[c].q.h3s.conn.ld.steps.len() as int);
            let xs = w2.ls[j].acts.skip(n);
            &&& starts_at(h, r, true, o, b, xs, m)
            &&& even(h, r, o, b)
            &&& polls_on(r, o)
            &&& all_low(r)
            &&& linked(b, r, o)
            &&& b.len() > 0
            &&& apart_all(pkts(h, woven(r, m, true, o, b, xs)))
            &&& settled(h, b)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs, gs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i), whole_of(run, units, i + 1));
    let j = w2.who[c];
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let xs = w2.ls[j].acts.skip(n);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i + 1);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i + 1);
    assert(judged_at(h, old, w, fs) && wholes(w.ls, fs) && wholes(w2.ls, gs)) by {
        reveal(seen_at);
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    let a = woven(r, m, true, o, b, xs);
    assert(gs == whole_next(old, u, new, w, w2, fs)) by {
        lemma_whole_step(run, units, i);
    }
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_next_one(old, u, new, w, w2, fs, j);
    assert(gs[j] == if on_road(old, new, c) { pathed(new.hist, a, b.len() as int, road(old, c), road(new, c)) } else { a });
    assert(starts(gs[j]) && starts(b)) by {
        reveal(wholes);
    }
    lemma_woven_strip(r, m, true, o, b, xs);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_linked_upto(h, cfg, run, units, i);
    let e = old.slots[c].q.h3s.conn.ld;
    assert(linked_slot(b, e)) by {
        reveal(linked_at);
    }
    reveal(linked_slot);
    lemma_linked_on(b, e, r);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_open_polled(h, cfg, run, units, i, c);
    lemma_polls_low(e, r);
    assert(streams_late(h, b)) by {
        assert(flights(h, b) =~= flights(h, b) + flights(h, xs.take(0)));
        lemma_late_at(h, r, o, b, xs, m, 0, b);
    }
    lemma_settled_at(h, cfg, run, units, i, c, b, r);
    lemma_whole_flights(h, w.ls, fs, j);
    assert(even(h, r, o, b)) by {
        reveal(even);
        assert(r.steps.take(o) =~= e.steps) by {
            reveal(LdRun::grew);
        }
    }
    assert(b.len() > 0) by {
        assert(w.ls[j].acts.len() > 0 && starts(w.ls[j].acts)) by {
            assert(world_ok(old, w)) by {
                reveal(unit_at);
            }
            assert(ticks_ok(old.hist, w.ls[j]));
        }
        reveal(wholes);
        crate::strip::lemma_strip_len(w.ls[j].acts);
        crate::strip::lemma_strip_len(b);
    }
    lemma_apart_of(h, cfg, run, units, i + 1, j);
    assert(pkts(h, a) == pkts(h, gs[j])) by {
        assert(starts(a));
        lemma_blind(h, a);
        lemma_blind(h, gs[j]);
        if on_road(old, new, c) {
            lemma_pathed_strip(new.hist, a, b.len() as int, road(old, c), road(new, c));
        }
    }
}

/// Each datagram of a transmit, where recovery's steps are woven in, says nothing again.
#[verifier::spinoff_prover]
proof fn lemma_hushed_each(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        all_low(r),
        linked(b, r, o),
        b.len() > 0,
        settled(h, b),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        apart_all(pkts(h, woven(r, m, true, o, b, xs))),
    ensures
        forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Sent ==> calm(h, weave(r, m, true, o, b, xs, v), xs[v]->Sent_ps),
{
    let a = woven(r, m, true, o, b, xs);
    assert forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Sent implies calm(h, weave(r, m, true, o, b, xs, v), xs[v]->Sent_ps) by {
        let f = weave(r, m, true, o, b, xs, v);
        lemma_weave_first(r, m, true, o, b, xs, v);
        assert(apart_all(pkts(h, f))) by {
            lemma_pkts_cat(h, f, a.skip(f.len() as int));
            assert(f + a.skip(f.len() as int) =~= a) by {
                assert(a.take(f.len() as int) == f);
            }
            lemma_apart_first(pkts(h, f), pkts(h, a));
        }
        lemma_hushed_act(h, r, o, b, xs, m, v, f);
        lemma_settled_weave(h, r, m, o, b, xs, v);
        let p = lemma_linked_before(h, r, o, b, xs, m, v, f);
        lemma_late_at(h, r, o, b, xs, m, v, f);
        lemma_settled_on(h, b, f);
    }
}

/// ... and of one that the transmit ended: what it sent before is as of an open one, and after that it sent closes.
#[verifier::spinoff_prover]
proof fn lemma_hushed_closed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        led_of(run, units, i).0.who[c] < led_of(run, units, i + 1).0.ls.len(),
        led(led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c]),
        leader(led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c]) == c,
        sent_hushed(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let b = whole_of(run, units, i)[j];
            // RFC 9000 §10.2: the steps of the transmit that ended it are woven in as far as it was open (`woven::whole_one`).
            &&& !ending_unit(run[i], run[i + 1], c) ==> sent_hushed(h, put_all(b, xs))
            &&& ending_unit(run[i], run[i + 1], c) ==> sent_hushed(
                h,
                woven(end_ld(run[i], units[i]->Transmit_now, run[i + 1], c), run[i + 1].slots[c].addrs, true,
                    run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, xs),
            )
        }),
{
    hide(server_ok_run);
    if run[i].slots[c].q.h3s.conn.v_phase_spec() is Open {
        lemma_hushed_ended(h, cfg, run, units, i, c);
        return;
    }
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let y = lemma_transmit_ends(h, cfg, run, units, i, c);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert(whole_of(run, units, i + 1)[j] == put_all(b, xs)) by {
        lemma_whole_step(run, units, i);
        lemma_next_one(old, u, new, w, w2, whole_of(run, units, i), j);
        assert(!ending_unit(old, new, c)) by {
            reveal(ending_unit);
        }
    }
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == a2[m + v]);
    }
    if ending_unit(run[i], run[i + 1], c) {
        lemma_hushed_ended(h, cfg, run, units, i, c, y);
    } else {
        // It was closed before this transmit: each datagram only closes.
        assert(run[i].slots.contains_key(c)) by {
            lemma_unit_at(h, cfg, run, units, i);
            assert(world_ok(run[i], w)) by {
                reveal(unit_at);
            }
            assert(run[i].slots.dom().contains(c));
        }
        assert(y.n <= m);
        lemma_put_all_sent(b, xs);
        assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent && calm(h, b + xs.take(v), xs[v]->Sent_ps) by {
            assert(xs[v]->Sent_ps == a2[m + v]->Sent_ps && all_close(xs[v]->Sent_ps)) by {
                reveal(closes_from);
                assert(a2[m + v] == xs[v]);
            }
            lemma_close_hushed(h, b + xs.take(v), xs[v]->Sent_ps);
        }
        lemma_hushed_sends(h, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    }
}

/// The transmit that ended the connection, recovery's steps woven in: a datagram sent while it was open is as of an open
/// one, and one after that closes.
#[verifier::spinoff_prover]
proof fn lemma_hushed_ended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        ending_unit(run[i], run[i + 1], c),
        sent_hushed(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& closes_from(a, y.n)
            &&& y.n <= m || y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
                && polls_on(y.r, e.ld.steps.len() as int)
            &&& end_ld(run[i], units[i]->Transmit_now, run[i + 1], c) == if y.n <= m { e.ld } else { y.r }
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            sent_hushed(
                h,
                woven(end_ld(run[i], units[i]->Transmit_now, run[i + 1], c), run[i + 1].slots[c].addrs, true,
                    run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], xs),
            )
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let r = end_ld(run[i], units[i]->Transmit_now, run[i + 1], c);
    let addrs = run[i + 1].slots[c].addrs;
    let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
    assert(addrs == run[i].slots[c].addrs) by {
        lemma_unit_at(h, cfg, run, units, i);
        reveal(server_ok_run);
        assert(unit_ok(run[i], units[i], run[i + 1]));
    }
    assert forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Sent implies calm(h, weave(r, addrs, true, o, b, xs, v), xs[v]->Sent_ps) by {
        if m + v < y.n {
            lemma_hushed_before(h, cfg, run, units, i, c, y, v);
            let zs = xs.take(y.n - m);
            crate::ending_home::lemma_weave_first(r, addrs, o, b, zs, xs.skip(y.n - m), v);
            assert(zs + xs.skip(y.n - m) =~= xs);
        } else {
            assert(xs[v]->Sent_ps == a2[m + v]->Sent_ps && all_close(xs[v]->Sent_ps)) by {
                reveal(closes_from);
                assert(a2[m + v] == xs[v]);
            }
            lemma_close_hushed(h, weave(r, addrs, true, o, b, xs, v), xs[v]->Sent_ps);
        }
    }
    lemma_hushed_woven(h, r, addrs, true, o, b, xs);
}

/// The packets of what is woven into `b`, the acts `a` without recovery's, are apart, as those of all the acts are.
#[verifier::spinoff_prover]
proof fn lemma_woven_apart(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, o: int, a: Seq<Act>, a2: Seq<Act>, b: Seq<Act>, g: Seq<Act>, m: int, n: int)
    requires
        apart_all(pkts(h, g)),
        starts(a),
        starts(b),
        strip(g) == strip(a2),
        strip(b) == strip(a),
        starts(g),
        b.len() > 0,
        m == a.len(),
        a.len() > 0,
        a.is_prefix_of(a2),
        0 <= n <= a2.len() - m,
        forall|q: int| 0 <= q < n ==> (#[trigger] a2.skip(m).take(n)[q]) is Sent,
    ensures
        apart_all(pkts(h, woven(r, addrs, true, o, b, a2.skip(m).take(n)))),
{
    let xs = a2.skip(m);
    let zs = xs.take(n);
    let z = b + xs;
    assert(a2 =~= a + xs);
    assert(pkts(h, b) == pkts(h, a)) by {
        lemma_blind(h, a);
        lemma_blind(h, b);
    }
    lemma_pkts_tail(h, b, a, xs);
    assert(pkts(h, z) == pkts(h, g)) by {
        assert(starts(a2)) by {
            assert(a =~= a2.subrange(0, a.len() as int));
            assert(a2[0] == a[0]);
        }
        lemma_blind(h, a2);
        lemma_blind(h, g);
    }
    let f = b + zs;
    lemma_pkts_cat(h, f, xs.skip(n));
    assert(f + xs.skip(n) =~= z);
    lemma_apart_first(pkts(h, f), pkts(h, z));
    let d = woven(r, addrs, true, o, b, zs);
    lemma_woven_strip(r, addrs, true, o, b, zs);
    lemma_strip_cat(b, zs);
    assert(starts(f)) by {
        assert(f[0] == b[0]);
    }
    lemma_blind(h, d);
    lemma_blind(h, f);
}

/// The acts without recovery's, of two lots.
proof fn lemma_strip_glue(a: Seq<Act>, b: Seq<Act>)
    ensures
        strip(a + b) == strip(a) + strip(b),
    decreases b.len(),
{
    reveal_with_fuel(strip, 2);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(strip(a) + strip(b) =~= strip(a));
    } else {
        lemma_strip_glue(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(strip(a + b) =~= strip(a) + strip(b));
    }
}

/// ... of one that was open before it: woven up to its last open datagram, the closes after that.
#[verifier::spinoff_prover]
proof fn lemma_hushed_ended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        sent_hushed(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        sent_hushed(h, whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    if y.n <= m {
        assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent && hushed(h, b + xs.take(v), xs[v]->Sent_ps) by {
            assert(xs[v]->Sent_ps == a2[m + v]->Sent_ps && all_close(xs[v]->Sent_ps)) by {
                assert(crate::home_end::quit_act(xs[v]));
                reveal(crate::home_end::quit_act);
            }
            lemma_close_hushed(h, b + xs.take(v), xs[v]->Sent_ps);
        }
        lemma_put_all_sent(b, xs);
        lemma_hushed_sends(h, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    } else {
        let k = y.n - m;
        let (zs, us) = (xs.take(k), xs.skip(k));
        let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
        let g = woven(y.r, y.addrs, true, o, b, zs);
        assert forall|v: int| 0 <= v < zs.len() && (#[trigger] zs[v]) is Sent implies hushed(h, weave(y.r, y.addrs, true, o, b, zs, v), zs[v]->Sent_ps) by {
            lemma_hushed_before(h, cfg, run, units, i, c, y, v);
        }
        lemma_hushed_woven(h, y.r, y.addrs, true, o, b, zs);
        assert forall|v: int| 0 <= v < us.len() implies (#[trigger] us[v]) is Sent && hushed(h, g + us.take(v), us[v]->Sent_ps) by {
            assert(us[v] == xs[k + v]);
            assert(all_close(us[v]->Sent_ps)) by {
                assert(crate::home_end::quit_act(xs[k + v]));
                reveal(crate::home_end::quit_act);
            }
            lemma_close_hushed(h, g + us.take(v), us[v]->Sent_ps);
        }
        lemma_put_all_sent(g, us);
        lemma_hushed_sends(h, g, us, us.len() as int);
        assert(us.take(us.len() as int) =~= us);
    }
}

/// The packets of a life's acts and of the first of a transmit's after them are apart (split from `lemma_hushed_before` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_apart_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        led_of(run, units, i).0.who.contains_key(c),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (a, a2) = (w.ls[j].acts, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && a.is_prefix_of(a2)
            &&& 0 <= v && a.len() + v < a2.len()
            &&& forall|q: int| 0 <= q < a2.skip(a.len() as int).len() ==> (#[trigger] a2.skip(a.len() as int)[q]) is Sent
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            apart_all(pkts(h, whole_of(run, units, i)[j] + xs.take(v)))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(wholes(w.ls, whole_of(run, units, i))) by {
        reveal(seen_at);
    }
    let f = b + xs.take(v);
    lemma_cfg_upto(h, cfg, run, units, i + 1);
    lemma_apart_of(h, cfg, run, units, i + 1, j);
    lemma_put_all_sent(b, xs);
    let g = whole_of(run, units, i + 1)[j];
    lemma_seen_at(h, cfg, run, units, i + 1);
    assert(starts(g) && strip(g) == strip(a2)) by {
        assert(wholes(w2.ls, whole_of(run, units, i + 1))) by {
            reveal(seen_at);
        }
        reveal(wholes);
    }
    assert(starts(b) && strip(b) == strip(a)) by {
        reveal(wholes);
    }
    let z = b + xs;
    assert(a2 =~= a + xs);
    assert(pkts(h, b) == pkts(h, a)) by {
        assert(starts(a)) by {
            assert(ticks_ok(run[i].hist, w.ls[j])) by {
                lemma_unit_at(h, cfg, run, units, i);
                assert(world_ok(run[i], w)) by {
                    reveal(unit_at);
                }
            }
        }
        lemma_blind(h, a);
        lemma_blind(h, b);
    }
    lemma_pkts_tail(h, b, a, xs);
    assert(pkts(h, z) == pkts(h, g)) by {
        assert(starts(a2)) by {
            assert(a.len() > 0) by {
                assert(world_ok(run[i], w)) by {
                    lemma_unit_at(h, cfg, run, units, i);
                    reveal(unit_at);
                }
                assert(ticks_ok(run[i].hist, w.ls[j]));
            }
            assert(ticks_ok(run[i].hist, w.ls[j])) by {
                assert(world_ok(run[i], w)) by {
                    lemma_unit_at(h, cfg, run, units, i);
                    reveal(unit_at);
                }
            }
            assert(starts(a));
            assert(a2[0] == a[0]);
        }
        lemma_blind(h, a2);
        lemma_blind(h, g);
    }
    lemma_pkts_cat(h, f, xs.skip(v));
    assert(f + xs.skip(v) =~= z);
    lemma_apart_first(pkts(h, f), pkts(h, z));
}

/// A datagram before the connection ended.
#[verifier::spinoff_prover]
proof fn lemma_hushed_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& e.v_phase_spec() is Open
            &&& 0 <= v && m + v < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let zs = xs.take(y.n - w.ls[j].acts.len() as int);
            calm(h, weave(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], zs, v), xs[v]->Sent_ps)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let zs = xs.take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|q: int| 0 <= q < xs.len() implies (#[trigger] xs[q]) is Sent by {
        assert(xs[q] == a2[m + q]);
    }
    assert forall|q: int| 0 <= q < zs.len() implies (#[trigger] zs[q]) is Sent by {
        assert(zs[q] == xs[q]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_linked_upto(h, cfg, run, units, i);
    assert(linked_slot(b, e)) by {
        reveal(linked_at);
    }
    reveal(linked_slot);
    lemma_linked_on(b, e, y.r);
    assert(run[i].slots.contains_key(c)) by {
        lemma_unit_at(h, cfg, run, units, i);
        assert(world_ok(run[i], w)) by {
            reveal(unit_at);
        }
        assert(run[i].slots.dom().contains(c));
    }
    lemma_polls_low(e, y.r);
    assert(even(h, y.r, o, b)) by {
        reveal(even);
        assert(y.r.steps.take(o) =~= e.steps) by {
            reveal(LdRun::grew);
        }
    }
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(wholes(w.ls, whole_of(run, units, i))) by {
        reveal(seen_at);
    }
    assert(b.len() > 0) by {
        lemma_unit_at(h, cfg, run, units, i);
        assert(world_ok(run[i], w)) by {
            reveal(unit_at);
        }
        assert(ticks_ok(run[i].hist, w.ls[j]));
        reveal(wholes);
        crate::strip::lemma_strip_len(w.ls[j].acts);
        crate::strip::lemma_strip_len(b);
    }
    assert(starts_at(h, y.r, true, o, b, zs, y.addrs));
    assert(streams_late(h, b)) by {
        assert(flights(h, b) =~= flights(h, b) + flights(h, zs.take(0)));
        lemma_late_at(h, y.r, o, b, zs, y.addrs, 0, b);
    }
    lemma_settled_at(h, cfg, run, units, i, c, b, y.r);
    assert(apart_all(pkts(h, woven(y.r, y.addrs, true, o, b, zs)))) by {
        lemma_cfg_upto(h, cfg, run, units, i + 1);
        lemma_apart_of(h, cfg, run, units, i + 1, j);
        lemma_put_all_sent(b, xs);
        let g = whole_of(run, units, i + 1)[j];
        lemma_seen_at(h, cfg, run, units, i + 1);
        assert(starts(g) && strip(g) == strip(a2)) by {
            assert(wholes(w2.ls, whole_of(run, units, i + 1))) by {
                reveal(seen_at);
            }
            reveal(wholes);
        }
        assert(starts(b) && strip(b) == strip(a)) by {
            reveal(wholes);
        }
        assert(ticks_ok(run[i].hist, w.ls[j]) && starts(a)) by {
            lemma_unit_at(h, cfg, run, units, i);
            assert(world_ok(run[i], w)) by {
                reveal(unit_at);
            }
        }
        lemma_woven_apart(h, y.r, y.addrs, o, a, a2, b, g, m, y.n - m);
    }
    lemma_hushed_each(h, y.r, o, b, zs, y.addrs);
    assert(zs[v] == xs[v]);
}

/// The acts without recovery's, of two one after the other.
proof fn lemma_strip_cat(a: Seq<Act>, b: Seq<Act>)
    ensures
        strip(a + b) == strip(a) + strip(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(strip(a) + strip(b) =~= strip(a));
    } else {
        lemma_strip_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(strip(a + b) =~= strip(a) + strip(b));
    }
}

/// Acts with the same packets, gone on by the same, still have the same.
proof fn lemma_pkts_tail(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>)
    requires
        pkts(h, a) == pkts(h, b),
    ensures
        pkts(h, a + ys) == pkts(h, b + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
        assert(b + ys =~= b);
    } else {
        lemma_pkts_tail(h, a, b, ys.drop_last());
        assert((a + ys).drop_last() =~= a + ys.drop_last());
        assert((b + ys).drop_last() =~= b + ys.drop_last());
        assert((a + ys).last() == (b + ys).last());
    }
}

/// No two packets of a space of a life have one number.
proof fn lemma_apart_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        apart_all(pkts(h, whole_of(run, units, k)[j])),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    lemma_cfg_upto(h, cfg, run, units, k);
    lemma_seen_at(h, cfg, run, units, k);
    let l = w.ls[j];
    assert(crate::numbers::lives_rise(w.ls) && wholes(w.ls, fs)) by {
        reveal(seen_at);
    }
    assert(starts(l.acts)) by {
        lemma_led_heard(h, cfg, run, units, k);
        assert(world_ok(run[k], w)) by {
            lemma_view_in(h, cfg, run, units, k);
        }
        assert(ticks_ok(run[k].hist, l));
    }
    assert(strip(fs[j]) == strip(l.acts) && starts(fs[j])) by {
        reveal(wholes);
    }
    crate::numbers::lemma_numbers_rise(h, l);
    crate::home_full::lemma_rise_apart(h, l);
    lemma_blind(h, fs[j]);
    lemma_blind(h, l.acts);
}

/// No datagram of any life says again what recovery had taken in the acknowledgment of, when it was sent.
#[verifier::spinoff_prover]
pub proof fn lemma_hushed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|j: int| 0 <= j < led_of(run, units, k).0.ls.len() ==> sent_hushed(h, #[trigger] whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0) by {
            reveal(server_ok_run);
        }
    } else {
        let i = k - 1;
        lemma_hushed_upto(h, cfg, run, units, i);
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        assert(whole_of(run, units, i).len() == led_of(run, units, i).0.ls.len()) by {
            assert(wholes(led_of(run, units, i).0.ls, whole_of(run, units, i))) by {
                reveal(seen_at);
            }
            reveal(wholes);
        }
        assert forall|j: int| 0 <= j < led_of(run, units, k).0.ls.len() implies sent_hushed(h, #[trigger] whole_of(run, units, k)[j]) by {
            lemma_hushed_life(h, cfg, run, units, i, j);
        }
    }
}

/// ... and so of the whole lives.
pub proof fn lemma_hushed_lives(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        sent_hushed(h, whole_of(run, units, units.len() as int)[j]),
{
    hide(server_ok_run);
    reveal(lives_are);
    lemma_hushed_upto(h, cfg, run, units, units.len() as int);
}

} // verus!
