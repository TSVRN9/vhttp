//! The recovery history of each life, by equality: `recs_of` folds the views of a run as `exact::led_of` does, and gives each life the
//! history (`LdRun`) of its own connection: that of the last state the connection was open in, or logged a datagram that was no
//! close. `recs.rs` proves that there is such a history; here it has a name, so a life's cannot be another's or made up.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
#[cfg(verus_keep_ghost)]
use crate::sealed::unit_gens;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::LdRun;
use quic::datagram::{PathId, SpecOutPacket};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;

verus! {

/// A recovery history, the addresses of the paths it names, and how many of the life's acts it is of: only closes were sent after.
pub struct Rec {
    pub r: LdRun,
    pub addrs: Map<PathId, Addr>,
    pub n: int,
}

/// Before a connection's first step (RFC 9002 A.4).
pub open spec fn rec_none() -> Rec {
    Rec { r: LdRun { first: path_slot(0), steps: Seq::empty() }, addrs: Map::empty(), n: 0 }
}

/// The history after `i` transmits from `x`, the life having done `m` acts before them. A close is in none.
pub open spec fn chain_rec(chain: Seq<SpecQuicServer>, addrs: Map<PathId, Addr>, m: int, x: Rec, i: int) -> Rec
    decreases i,
{
    if i <= 0 {
        x
    } else if chain[i].h3s.conn.v_phase_spec() is Open || !quic::conn::only_close(last_dgram(chain[i])) {
        Rec { r: chain[i].h3s.conn.ld, addrs, n: m + i }
    } else {
        chain_rec(chain, addrs, m, x, i - 1)
    }
}

/// The states a transmit unit passed through: those that end with its last send, where there are such (`one_send`).
pub open spec fn chain_of(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> (Seq<SpecQuicServer>, Seq<PathId>) {
    if exists|x: (Seq<SpecQuicServer>, Seq<PathId>)| #[trigger] ends_sent(old, slot, now, new, x) {
        choose|x: (Seq<SpecQuicServer>, Seq<PathId>)| #[trigger] ends_sent(old, slot, now, new, x)
    } else {
        choose|x: (Seq<SpecQuicServer>, Seq<PathId>)| #[trigger] sends_chain(old, slot, now, new, x.0, x.1)
    }
}

/// The history of the life that slot `c` leads, `x` before the unit, when it had done `m` acts; it has done `m2` now.
pub open spec fn rec_next(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, m: int, m2: int, x: Rec) -> Rec {
    if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        Rec { r: new.slots[c].q.h3s.conn.ld, addrs: new.slots[c].addrs, n: m2 }
    } else {
        match u {
            Unit::Transmit { slot, now } if slot == c => chain_rec(
                chain_of(old, slot, now, new).0,
                old.slots[c].addrs,
                m,
                x,
                new.hist.len() - old.hist.len(),
            ),
            _ => x,
        }
    }
}

/// The histories of the lives `w2` after a unit; of those before it, `w`, they were `xs`.
pub open spec fn recs_next(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, xs: Seq<Rec>) -> Seq<Rec> {
    Seq::new(
        w2.ls.len(),
        |j: int|
            {
                let x = if j < w.ls.len() { xs[j] } else { rec_none() };
                if led(w2, j) {
                    rec_next(old, u, new, leader(w2, j), if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }, w2.ls[j].acts.len() as int, x)
                } else {
                    x
                }
            },
    )
}

/// The recovery histories of the lives of a run, at view `k`.
pub open spec fn recs_of(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> Seq<Rec>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        recs_next(run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0, recs_of(run, units, k - 1))
    }
}

/// `xs` are, life by life, histories that RFC 9002 allows, each of the packets in flight that its life sent.
#[verifier::opaque]
pub open spec fn recs_are(h: Seq<Ev>, ls: Seq<Life>, xs: Seq<Rec>) -> bool {
    &&& xs.len() == ls.len()
    &&& forall|j: int| 0 <= j < ls.len() ==> rec_told(h, (#[trigger] ls[j]).acts, xs[j].r, xs[j].addrs, xs[j].n)
}

/// Every life has the history of its own connection.
#[verifier::opaque]
pub open spec fn recovered(run: Seq<SpecServer>, units: Seq<Unit>, h: Seq<Ev>, ls: Seq<Life>) -> bool {
    recs_are(h, ls, recs_of(run, units, units.len() as int))
}

/// The recovery histories of a run are the same in a longer one.
pub proof fn lemma_recs_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run0.is_prefix_of(run),
        units0.is_prefix_of(units),
        run0.len() == units0.len() + 1,
        0 <= k <= units0.len(),
    ensures
        recs_of(run, units, k) == recs_of(run0, units0, k),
    decreases k,
{
    if k > 0 {
        lemma_recs_prefix(run0, units0, run, units, k - 1);
        lemma_led_prefix(run0, units0, run, units, k - 1);
        lemma_led_prefix(run0, units0, run, units, k);
        assert(run[k - 1] == run0[k - 1] && run[k] == run0[k] && units[k - 1] == units0[k - 1]);
    }
}

/// One transmit of a chain: a close is in no history, and any other datagram is in the connection's.
#[verifier::spinoff_prover]
proof fn lemma_chain_one(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer, addrs: Map<PathId, Addr>, t: u64, at: int, path: PathId,
    out: Seq<u8>, x: Rec, gens: Seq<nat>)
    requires
        conn_rec(h, a, p.h3s.conn, addrs, t),
        rec_told(h, a, x.r, x.addrs, x.n),
        transmit_step(p, t, q, Some(path), out),
        addrs.contains_key(path),
        ev_peer(h[at]) == addrs[path],
        ev_now(h[at]) == t,
    ensures
        ({
            let b = a.push(Act::Sent { at, ps: last_dgram(q).packets, gens });
            if q.h3s.conn.v_phase_spec() is Open || !quic::conn::only_close(last_dgram(q)) {
                rec_told(h, b, q.h3s.conn.ld, addrs, b.len() as int)
            } else {
                rec_told(h, b, x.r, x.addrs, x.n)
            }
        }),
{
    reveal(conn_rec);
    lemma_rec_transmit(p, t, q, Some(path), out);
    if q.h3s.conn.v_phase_spec() is Open || !quic::conn::only_close(last_dgram(q)) {
        lemma_told_sent_one(h, a, p.h3s.conn.ld, q.h3s.conn.ld, addrs, t, at, path, last_dgram(q).packets, gens);
    } else {
        lemma_told_close(h, a, x.r, x.addrs, x.n, at, last_dgram(q).packets, gens);
    }
}

/// The history after `i` transmits of a unit is one of the acts done by then.
#[verifier::spinoff_prover]
proof fn lemma_chain_rec(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>, x: Rec,
    gs: Seq<Seq<nat>>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.is_prefix_of(new.hist),
        conn_rec(new.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, now),
        rec_told(new.hist, a, x.r, x.addrs, x.n),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        ({
            let (b, y) = (
                a + sent_acts(old.hist.len() as int, old.slots[c].q, chain[i], i, gs),
                chain_rec(chain, old.slots[c].addrs, a.len() as int, x, i),
            );
            rec_told(new.hist, b, y.r, y.addrs, y.n)
        }),
    decreases i,
{
    let (n, q0) = (old.hist.len() as int, old.slots[c].q);
    if i == 0 {
        assert(a + sent_acts(n, q0, chain[0], 0, gs) =~= a);
    } else {
        let k = i - 1;
        assert(acts_rec(new.hist, a)) by { reveal(acts_rec) }
        lemma_rec_chain(old, c, now, new, chain, paths, a, gs, k);
        lemma_chain_rec(old, c, now, new, chain, paths, a, x, gs, k);
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, k));
        let e = new.hist[n + k];
        let (p, q) = (chain[k], chain[i]);
        lemma_sent_transmit(p, now, q, Some(paths[k]), ev_data(e));
        let b = a + sent_acts(n, q0, p, k, gs);
        lemma_chain_one(new.hist, b, p, q, old.slots[c].addrs, now, n + k, paths[k], ev_data(e), chain_rec(chain, old.slots[c].addrs, a.len() as int, x, k), gs[k]);
        assert(b.push(Act::Sent { at: n + k, ps: last_dgram(q).packets, gens: gs[k] }) =~= a + sent_acts(n, q0, q, i, gs));
    }
}

/// The life that a transmit unit sent for, its connection closed by now.
#[verifier::spinoff_prover]
proof fn lemma_sent_rec(old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>, x: Rec, gs: Seq<Seq<nat>>)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist),
        conn_rec(new.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, now),
        rec_told(new.hist, a, x.r, x.addrs, x.n),
    ensures
        ({
            let k = new.hist.len() - old.hist.len();
            let y = chain_rec(chain_of(old, c, now, new).0, old.slots[c].addrs, a.len() as int, x, k);
            rec_told(new.hist, a + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, k, gs), y.r, y.addrs, y.n)
        }),
{
    let (chain0, paths0) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let x0 = (chain0, paths0);
    assert(sends_chain(old, c, now, new, x0.0, x0.1));
    let (chain, paths) = chain_of(old, c, now, new);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_rec(old, c, now, new, chain, paths, a, x, gs, k);
    let (q0, p, q) = (old.slots[c].q, chain[k], chain[k + 1]);
    assert(q == new.slots[c].q);
    if q != p {
        lemma_sent_transmit(p, now, q, None, Seq::empty());
        assert(sent_acts(old.hist.len() as int, q0, p, k, gs) =~= sent_acts(old.hist.len() as int, q0, q, k, gs)) by {
            assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
        }
    }
}

/// `rec_none` is of a life that sent nothing yet.
proof fn lemma_none_told(h: Seq<Ev>, a: Seq<Act>)
    requires
        unsent(Seq::empty(), a),
    ensures
        rec_told(h, a, rec_none().r, rec_none().addrs, 0),
{
    reveal(ld_ok);
    reveal_with_fuel(sents, 1);
    reveal(tied);
    reveal(closes_from);
    assert(a.take(0) =~= Seq::<Act>::empty());
}

/// One unit, on one life.
#[verifier::spinoff_prover]
proof fn lemma_recs_life(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, xs: Seq<Rec>, j: int)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        world_ok(old, w),
        world_ok(new, w2),
        recs_told(old, w),
        recs_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        u matches Unit::Transmit { slot, now } ==> acts_sent(old, slot, now, new, w, w2),
        recs_are(old.hist, w.ls, xs),
        0 <= j < w2.ls.len(),
    ensures
        ({
            let y = recs_next(old, u, new, w, w2, xs)[j];
            rec_told(new.hist, w2.ls[j].acts, y.r, y.addrs, y.n)
        }),
{
    reveal(recs_are);
    let (a, b) = (if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, w2.ls[j].acts);
    let c = leader(w2, j);
    if led(w2, j) {
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        assert(new.slots.dom().contains(c));
    }
    if led(w2, j) && new.slots[c].q.h3s.conn.v_phase_spec() is Open {
        reveal(conn_rec);
    } else if u is Transmit {
        lemma_recs_sent(old, u, new, w, w2, xs, j);
    } else {
        lemma_unsent(old, new, w, w2, j);
        if j < w.ls.len() {
            lemma_owned_in(old, w, j);
            lemma_told_on(old.hist, new.hist, a, b, xs[j].r, xs[j].addrs, xs[j].n);
        } else {
            lemma_none_told(new.hist, b);
        }
    }
}

/// ... a transmit's, of a life whose connection is not open after it.
#[verifier::spinoff_prover]
proof fn lemma_recs_sent(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, xs: Seq<Rec>, j: int)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        world_ok(old, w),
        world_ok(new, w2),
        recs_told(old, w),
        u is Transmit,
        acts_sent(old, u->Transmit_slot, u->Transmit_now, new, w, w2),
        recs_are(old.hist, w.ls, xs),
        0 <= j < w2.ls.len(),
        !(led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let y = recs_next(old, u, new, w, w2, xs)[j];
            rec_told(new.hist, w2.ls[j].acts, y.r, y.addrs, y.n)
        }),
{
    reveal(recs_are);
    reveal(acts_sent);
    let (c, now) = (u->Transmit_slot, u->Transmit_now);
    let a = w.ls[j].acts;
    assert(unsent(a, a)) by {
        assert(a.take(a.len() as int) =~= a);
    }
    lemma_owned_in(old, w, j);
    lemma_told_on(old.hist, new.hist, a, a, xs[j].r, xs[j].addrs, xs[j].n);
    assert(w2.who.contains_key(c));
    if w.who[c] == j {
        assert(led(w2, j));
        let d = leader(w2, j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
        assert(d == c);
        lemma_conn_rec_on(old.hist, new.hist, a, a, old.slots[c].q, old.slots[c].q, old.slots[c].addrs, old.slots[c].addrs, now, now);
        lemma_sent_rec(old, c, now, new, a, xs[j], unit_gens(old, c, now, new));
    } else if led(w2, j) {
        let d = leader(w2, j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
        assert(d != c);
    }
}

/// One unit.
#[verifier::spinoff_prover]
pub proof fn lemma_recs_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, xs: Seq<Rec>)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        world_ok(old, w),
        world_ok(new, w2),
        recs_told(old, w),
        recs_told(new, w2),
        grows(w.ls, w2.ls),
        carried(w, w2),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        u matches Unit::Transmit { slot, now } ==> acts_sent(old, slot, now, new, w, w2),
        recs_are(old.hist, w.ls, xs),
    ensures
        recs_are(new.hist, w2.ls, recs_next(old, u, new, w, w2, xs)),
{
    let ys = recs_next(old, u, new, w, w2, xs);
    assert forall|j: int| 0 <= j < w2.ls.len() implies rec_told(new.hist, (#[trigger] w2.ls[j]).acts, ys[j].r, ys[j].addrs, ys[j].n) by {
        lemma_recs_life(old, u, new, w, w2, xs, j);
    }
    reveal(recs_are);
}

/// The same lives with what they wrote filled in: their histories are the same.
pub proof fn lemma_recs_are_filled(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, f: World, xs: Seq<Rec>)
    requires
        recs_are(new.hist, w2.ls, recs_next(old, u, new, w, w2, xs)),
        f.who == w2.who,
        f.ls.len() == w2.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts,
    ensures
        recs_are(new.hist, f.ls, recs_next(old, u, new, w, f, xs)),
{
    reveal(recs_are);
    assert forall|j: int| 0 <= j < f.ls.len() implies led(f, j) == led(w2, j) && leader(f, j) == leader(w2, j) by {
        if led(f, j) {
            let c = choose|c: ConnId| #[trigger] f.who.contains_key(c) && f.who[c] == j;
            assert(w2.who.contains_key(c) && w2.who[c] == j);
        }
        if led(w2, j) {
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
            assert(f.who.contains_key(c) && f.who[c] == j);
        }
    }
    assert(recs_next(old, u, new, w, f, xs) =~= recs_next(old, u, new, w, w2, xs));
    assert forall|j: int| 0 <= j < f.ls.len() implies rec_told(
        new.hist,
        (#[trigger] f.ls[j]).acts,
        recs_next(old, u, new, w, f, xs)[j].r,
        recs_next(old, u, new, w, f, xs)[j].addrs,
        recs_next(old, u, new, w, f, xs)[j].n,
    ) by {
        assert(w2.ls[j].acts == f.ls[j].acts);
    }
}

} // verus!
