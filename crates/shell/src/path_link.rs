//! Each datagram a life sent went to the address of the path its connection logged it on (row reset-token-addr): the link that
//! `amps::sent_held` lacks, which says only that the address is some path's. With it, what quic says of an ID and a path (a
//! datagram went under the ID on the path: `cid_went`) is said of an address (RFC 9000 §10.3.1). By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, lemma_moved_at, slot_amp};
use crate::exact::*;
use crate::h3_told::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::recs::addrs_grew;
use crate::theorem::*;
use crate::wrote::*;
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Where the datagrams of the acts `a` went, in order.
pub open spec fn sent_to(h: Seq<Ev>, a: Seq<Act>) -> Seq<Addr>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        match a.last() {
            Act::Sent { at, .. } => sent_to(h, a.drop_last()).push(ev_peer(h[at])),
            _ => sent_to(h, a.drop_last()),
        }
    }
}

/// Each datagram of the log of slot `s` went to the address of its path, as the acts `a` have it.
pub open spec fn slot_path(h: Seq<Ev>, a: Seq<Act>, s: SpecSlot) -> bool {
    let log = s.q.h3s.conn.v_out_log();
    &&& sent_to(h, a).len() == log.len()
    &&& forall|n: int| 0 <= n < log.len() ==> s.addrs.contains_key((#[trigger] log[n]).path) && sent_to(h, a)[n] == s.addrs[log[n].path]
}

#[verifier::opaque]
pub open spec fn paths_told(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> slot_path(h, w.ls[w.who[c]].acts, s.slots[c])
}

/// The acts after the first `n` of `a` sent nothing.
spec fn quiet_from(a: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Sent)
}

proof fn lemma_sent_to_quiet(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        quiet_from(b, a.len() as int),
    ensures
        sent_to(h, b) == sent_to(h, a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(!(b[b.len() - 1] is Sent));
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(quiet_from(q, a.len() as int)) by {
            assert forall|i: int| a.len() <= i < q.len() implies !((#[trigger] q[i]) is Sent) by {
                assert(b[i] == q[i]);
            }
        }
        lemma_sent_to_quiet(h, a, q);
    }
}

/// The `n`th datagram of the acts `a`, as an act of theirs.
pub proof fn lemma_sent_nth(h: Seq<Ev>, a: Seq<Act>, n: int) -> (i: int)
    requires
        0 <= n < sent_to(h, a).len(),
    ensures
        0 <= i < a.len(),
        a[i] is Sent,
        ev_peer(h[a[i]->Sent_at]) == sent_to(h, a)[n],
        sents(a).len() == sent_to(h, a).len(),
        a[i]->Sent_ps == sents(a)[n],
    decreases a.len(),
{
    lemma_sent_counts(h, a);
    let q = a.drop_last();
    lemma_sent_counts(h, q);
    if a.last() is Sent && n == sent_to(h, q).len() {
        a.len() - 1
    } else {
        let i = lemma_sent_nth(h, q, n);
        assert(a[i] == q[i]);
        i
    }
}

proof fn lemma_sent_counts(h: Seq<Ev>, a: Seq<Act>)
    ensures
        sents(a).len() == sent_to(h, a).len(),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_sent_counts(h, a.drop_last());
    }
}

/// The acts of the first `i` sends of a transmit unit go where the log's paths say.
#[verifier::spinoff_prover]
proof fn lemma_chain_path(h: Seq<Ev>, h1: Seq<Ev>, n: int, s0: SpecSlot, now: u64, paths: Seq<quic::datagram::PathId>, chain: Seq<SpecQuicServer>, k: int,
    a: Seq<Act>, gs: Seq<Seq<nat>>, i: int)
    requires
        0 <= i <= k,
        chain[0] == s0.q,
        forall|x: int| 0 <= x < k ==> #[trigger] sent_at(h1, n, s0, now, paths, chain, x),
        slot_path(h, a, s0),
        h1.is_prefix_of(h),
        0 <= n && h1.len() == n + k,
    ensures
        slot_path(h, a + sent_acts(n, s0.q, chain[i], i, gs), SpecSlot { q: chain[i], ..s0 }),
    decreases i,
{
    if i == 0 {
        assert(a + sent_acts(n, s0.q, chain[0], 0, gs) =~= a);
    } else {
        let y = i - 1;
        lemma_chain_path(h, h1, n, s0, now, paths, chain, k, a, gs, y);
        assert(sent_at(h1, n, s0, now, paths, chain, y));
        assert(h1[n + y] == h[n + y]);
        let (xs, ys) = (sent_acts(n, s0.q, chain[y], y, gs), sent_acts(n, s0.q, chain[i], i, gs));
        lemma_chain_log(h1, n, s0, now, paths, chain, k, y);
        lemma_chain_log(h1, n, s0, now, paths, chain, k, i);
        lemma_sent_transmit(chain[y], now, chain[i], Some(paths[y]), ev_data(h[n + y]));
        let (p, q) = (chain[y].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(q == p.push(q.last()));
        let x = Act::Sent { at: n + y, ps: q.last().packets, gens: gs[y] };
        assert(ys =~= xs.push(x));
        assert((a + xs).push(x) =~= a + ys);
        assert((a + ys).drop_last() =~= a + xs);
        assert((a + ys).last() == x);
        let (u, v) = (sent_to(h, a + xs), sent_to(h, a + ys));
        assert(v == u.push(ev_peer(h[n + y])));
        assert forall|m: int| 0 <= m < q.len() implies s0.addrs.contains_key((#[trigger] q[m]).path) && v[m] == s0.addrs[q[m].path] by {
            if m < p.len() {
                assert(q[m] == p[m]);
                assert(v[m] == u[m]);
            } else {
                assert(q[m] == q.last());
            }
        }
    }
}

/// A transmit unit's slot.
#[verifier::spinoff_prover]
proof fn lemma_transmit_path(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>)
    requires
        sent_ok(old, c, now, new),
        new.hist.is_prefix_of(h),
        slot_path(h, a, old.slots[c]),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        slot_path(h, a + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, c, now, new)), new.slots[c]),
{
    let n = old.hist.len() as int;
    let k = new.hist.len() - n;
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let (q0, q, s0) = (old.slots[c].q, new.slots[c].q, old.slots[c]);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    lemma_chain_path(h, new.hist, n, s0, now, paths, chain, k, a, gs, k);
    let p = chain[k];
    assert(q == chain[k + 1]);
    if q != p {
        lemma_sent_transmit(p, now, q, None, Seq::empty());
    }
    assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
    lemma_chain_log(new.hist, n, s0, now, paths, chain, k, k);
    assert(sent_acts(n, q0, p, k, gs) =~= sent_acts(n, q0, q, k, gs));
    assert(new.slots[c].addrs == s0.addrs);
}

/// A unit that logs nothing sent adds no act that sent something.
proof fn lemma_quiet_new(old: SpecServer, new: SpecServer, w: World, v: World, j: int)
    requires
        sends_new(old, new, w, v),
        logs_same(old, new),
        0 <= j < v.ls.len(),
    ensures
        quiet_from(v.ls[j].acts, if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }),
{
    let k = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    assert forall|i: int| k <= i < v.ls[j].acts.len() implies !((#[trigger] v.ls[j].acts[i]) is Sent) by {
        if let Act::Sent { at, ps, .. } = v.ls[j].acts[i] {
            let (c, m) = choose|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, at, ps) && v.who.contains_key(c) && v.who[c] == j;
            assert(sent_log(new.slots[c].q) == sent_log(old.slots[c].q));
        }
    }
}

/// A slot made in the unit: its connection has logged nothing, and its life sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_born_path(h: Seq<Ev>, old: SpecServer, new: SpecServer, w: World, v: World, c: ConnId)
    requires
        world_ok(old, w),
        sends_told(new, v),
        carried(w, v),
        sends_new(old, new, w, v),
        v.who.contains_key(c),
        !w.who.contains_key(c),
    ensures
        slot_path(h, v.ls[v.who[c]].acts, new.slots[c]),
{
    let j = v.who[c];
    assert(world_ok(new, v));
    assert(0 <= j < v.ls.len());
    let a = v.ls[j].acts;
    assert(sents(a) == sent_log(new.slots[c].q));
    lemma_sent_counts(h, a);
    assert(!old.slots.contains_key(c)) by {
        assert(w.who.dom() == old.slots.dom());
    }
    assert(j >= w.ls.len());
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Sent) by {
        if let Act::Sent { at, ps, .. } = v.ls[j].acts[i] {
            let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(old, new, d, m, at, ps) && v.who.contains_key(d) && v.who[d] == j;
            assert(d == c);
        }
    }
    lemma_sent_to_quiet(h, Seq::<Act>::empty(), a);
}

/// A slot that was there, by a transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_sent_slot(h: Seq<Ev>, old: SpecServer, slot: ConnId, now: u64, new: SpecServer, w: World, v: World, c: ConnId)
    requires
        world_ok(old, w),
        sent_ok(old, slot, now, new),
        new.hist.is_prefix_of(h),
        acts_sent(old, slot, now, new, w, v),
        v.who.contains_key(c),
        w.who.contains_key(c),
        slot_path(h, w.ls[w.who[c]].acts, old.slots[c]),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        slot_path(h, v.ls[v.who[c]].acts, new.slots[c]),
{
    let j = w.who[c];
    assert(old.slots.contains_key(c) && 0 <= j < w.ls.len()) by {
        assert(w.who.dom().contains(c));
    }
    lemma_transmit_acts(old, slot, now, new, w, v, j);
    if slot == c {
        lemma_transmit_path(h, old, c, now, new, w.ls[j].acts);
    } else {
        assert(new.slots[c] == old.slots[c]);
        assert(w.who.contains_key(slot)) by {
            assert(old.slots.contains_key(slot));
            assert(w.who.dom().contains(slot));
        }
        assert(w.who[slot] != j);
    }
}

/// A slot that was there, by any other unit.
#[verifier::spinoff_prover]
proof fn lemma_quiet_slot(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, v: World, c: ConnId)
    requires
        world_ok(old, w),
        sends_told(new, v),
        unit_ok(old, u, new),
        unit_turn(old, u),
        !(u is Transmit),
        grows(w.ls, v.ls),
        sends_new(old, new, w, v),
        logs_same(old, new),
        v.who.contains_key(c),
        w.who.contains_key(c),
        slot_path(h, w.ls[w.who[c]].acts, old.slots[c]),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        slot_path(h, v.ls[v.who[c]].acts, new.slots[c]),
{
    let j = w.who[c];
    assert(v.who[c] == j);
    assert(world_ok(new, v));
    assert(new.slots.contains_key(c)) by {
        assert(v.who.dom() == new.slots.dom());
        assert(v.who.dom().contains(c));
    }
    assert(old.slots.contains_key(c) && 0 <= j < w.ls.len()) by {
        assert(w.who.dom() == old.slots.dom());
        assert(w.who.dom().contains(c));
    }
    assert(life_grows(w.ls[j], v.ls[j]));
    lemma_quiet_new(old, new, w, v, j);
    lemma_sent_to_quiet(h, w.ls[j].acts, v.ls[j].acts);
    crate::recs::lemma_slot_on(old, u, new, c);
    assert(addrs_grew(old.slots[c].addrs, new.slots[c].addrs));
    assert(new.slots[c].q.h3s.conn.v_out_log() == old.slots[c].q.h3s.conn.v_out_log());
}

proof fn lemma_transmit_acts(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, w: World, v: World, j: int)
    requires
        acts_sent(old, slot, now, new, w, v),
        0 <= j < w.ls.len(),
    ensures
        v.who == w.who,
        v.ls[j].acts == if w.who[slot] == j {
            w.ls[j].acts + sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, slot, now, new))
        } else {
            w.ls[j].acts
        },
{
    reveal(acts_sent);
}

/// What HTTP/3 read and answered sends nothing: one slot of the lives of the next view.
#[verifier::spinoff_prover]
proof fn lemma_slot_said_path(h: Seq<Ev>, v: World, w2: World, s: SpecServer, c: ConnId)
    requires
        world_ok(s, v),
        w2.who == v.who,
        says(v.ls, w2.ls),
        w2.who.contains_key(c),
        slot_path(h, v.ls[v.who[c]].acts, s.slots[c]),
    ensures
        slot_path(h, w2.ls[w2.who[c]].acts, s.slots[c]),
{
    let j = v.who[c];
    let (l, m) = (v.ls[j], w2.ls[j]);
    assert(said_on(l, m));
    assert(l.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(l.acts.len() as int) =~= l.acts);
    }
    assert(quiet_from(m.acts, l.acts.len() as int)) by {
        assert forall|i: int| l.acts.len() <= i < m.acts.len() implies !((#[trigger] m.acts[i]) is Sent) by {
            assert(is_said(m.acts[i]));
        }
    }
    lemma_sent_to_quiet(h, l.acts, m.acts);
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_paths_step(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, v: World, w2: World)
    requires
        world_ok(old, w),
        sends_told(new, v),
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.hist.is_prefix_of(h),
        v == moved_next(old, u, new, w),
        grows(w.ls, v.ls),
        carried(w, v),
        sends_new(old, new, w, v),
        u is Transmit || logs_same(old, new),
        u matches Unit::Transmit { slot, now } ==> acts_sent(old, slot, now, new, w, v),
        w2.who == v.who,
        says(v.ls, w2.ls),
        paths_told(h, old, w),
        amps_told(h, old, w),
    ensures
        paths_told(h, new, w2),
{
    reveal(paths_told);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies slot_path(h, w2.ls[w2.who[c]].acts, new.slots[c]) by {
        if w.who.contains_key(c) {
            assert(slot_amp(h, old, w, c)) by {
                reveal(amps_told);
            }
            assert(old.slots[c].q.h3s.conn.rs is Some) by {
                reveal(amp_told);
            }
            if u is Transmit {
                let (slot, now) = (u->Transmit_slot, u->Transmit_now);
                assert(sent_ok(old, slot, now, new));
                lemma_sent_slot(h, old, slot, now, new, w, v, c);
            } else {
                lemma_quiet_slot(h, old, u, new, w, v, c);
            }
        } else {
            lemma_born_path(h, old, new, w, v, c);
        }
        lemma_slot_said_path(h, v, w2, new, c);
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        paths_told(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_paths_upto(h, cfg, run, units, i);
        lemma_amps_upto(h, cfg, run, units, i);
        crate::credit::lemma_step_of(h, cfg, run, units, i);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        assert(acts_as_of(w2, acts_next(run[i], units[i], run[k], w))) by {
            reveal(led_next);
        }
        let v = lemma_moved_at(h, cfg, run, units, i);
        let a = acts_next(run[i], units[i], run[k], w);
        crate::h3_told::lemma_moved(run[i], units[i], run[k], w);
        lemma_paths_step(h, run[i], units[i], run[k], w, v, a);
        lemma_paths_acts(h, run[k], a, w2);
    } else {
        reveal(paths_told);
    }
}

/// `w` is `v`, but for what its lives wrote and drew.
spec fn acts_as_of(w: World, v: World) -> bool {
    &&& w.who == v.who && w.ls.len() == v.ls.len()
    &&& forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w.ls[j]).acts == v.ls[j].acts
}

proof fn lemma_paths_acts(h: Seq<Ev>, s: SpecServer, v: World, w: World)
    requires
        paths_told(h, s, v),
        acts_as_of(w, v),
        forall|c: ConnId| #[trigger] v.who.contains_key(c) ==> 0 <= v.who[c] < v.ls.len(),
    ensures
        paths_told(h, s, w),
{
    reveal(paths_told);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies slot_path(h, w.ls[w.who[c]].acts, s.slots[c]) by {
        assert(v.who.contains_key(c));
        assert(w.ls[w.who[c]].acts == v.ls[v.who[c]].acts);
    }
}

/// A datagram that the connection of slot `c` logged on a path is a datagram its life sent to the path's address.
#[verifier::spinoff_prover]
pub proof fn lemma_logged_sent(h: Seq<Ev>, a: Seq<Act>, s: SpecSlot, n: int) -> (i: int)
    requires
        slot_path(h, a, s),
        sents(a) == sent_log(s.q),
        0 <= n < s.q.h3s.conn.v_out_log().len(),
    ensures
        0 <= i < a.len(),
        a[i] is Sent,
        ev_peer(h[a[i]->Sent_at]) == s.addrs[s.q.h3s.conn.v_out_log()[n].path],
        a[i]->Sent_ps == s.q.h3s.conn.v_out_log()[n].packets,
{
    let i = lemma_sent_nth(h, a, n);
    assert(s.q.h3s.conn.v_out_log()[n].path == s.q.h3s.conn.v_out_log()[n].path);
    i
}

} // verus!
