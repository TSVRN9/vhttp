//! Every open connection's life says what its recovery decided and counted (`home_lasting::linked`), whatever path its client is on; and so no
//! datagram of any life sends stream data again once recovery took in its acknowledgment (`all_hushed`; RFC 9000 §13.3, §3.3). `home_lasting`
//! has the same of a client that stayed at one address, beside what else it says of such a one. Proof only.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home_cc::*;
use crate::home_lasting::*;
use crate::plain::{all_plain, lemma_plain_upto};
use crate::home_rtt::{lemma_cfg_upto, lemma_next_pathed, lemma_same_who, lemma_seen_at};
use crate::home_unit::seen_at;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::recs::flights;
use crate::pathed::{lemma_last_opened, lemma_turned_last, on_road, pathed, road, turned};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::lemma_led_step;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::sents;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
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
}

#[verifier::opaque]
pub open spec fn linked_at(s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> linked_slot(fs[w.who[c]], s.slots[c].q.h3s.conn.ld)
}

/// A datagram or a wakeup keeps it.
#[verifier::spinoff_prover]
proof fn lemma_linked_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        linked_at(old, w, fs),
        all_plain(w2.ls),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        linked_slot(whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld),
{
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
    } else {
        assert(ld_ok(r));
        let none = r.steps.take(0);
        assert(none.len() == 0);
        assert(sents(none).len() == 0) by {
            reveal_with_fuel(sents, 2);
        }
        lemma_linked_none(r, 0);
    }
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
            lemma_linked_unit(h, cfg, old, u, new, w, w2, fs, c);
        }
    }
}

} // verus!
