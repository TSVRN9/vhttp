//! Where a transmit's polls made room among the records of loss recovery (RFC 9002 §6.2.4): each poll makes room before its first packet
//! (`ld_run::ld_polled`), so the history of the transmit made room only between its datagrams, never between two packets of one
//! (`rooms_between`). `home_fits` takes of it that a datagram that takes of the records kept for probes fits the window all of whose
//! packets it was gated on (RFC 9002 §7).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home_unit::acts_as;
use crate::home_end::lemma_transmit_acts;
use crate::judged_run::{lemma_flights_cat, lemma_flights_marks, lemma_whole_flights};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdAct;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recovered::{chain_of, chain_rec, Rec};
use crate::recs::*;
#[cfg(verus_keep_ghost)]
use crate::sealed::unit_gens;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::lemma_polled_rooms;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_polled, makes_room, sents};
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;

verus! {

/// From step `o` on `r` made room only once it had sent as many packets as the acts `b` and the first `n` datagrams of `xs` did, for some
/// `n`.
#[verifier::opaque]
pub open spec fn rooms_between(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    forall|v: int| o <= v < r.steps.len() && makes_room((#[trigger] r.steps[v]).act) ==> exists|n: int|
        0 <= n <= xs.len() && sents(r.steps.take(v)).len() == (#[trigger] flights(h, b + xs.take(n))).len()
}

/// State `n` of a transmit's chain has a history: it is where the chain began, open, or it sent more than a close.
pub open spec fn ran(chain: Seq<SpecQuicServer>, n: int) -> bool {
    n == 0 || chain[n].h3s.conn.v_phase_spec() is Open || !quic::conn::only_close(last_dgram(chain[n]))
}

/// From step `o` on `r` made room only where it had sent what one of the states up to `chain[i]` had.
#[verifier::opaque]
pub open spec fn rooms_at(r: LdRun, o: int, chain: Seq<SpecQuicServer>, i: int) -> bool {
    forall|v: int| o <= v < r.steps.len() && makes_room((#[trigger] r.steps[v]).act) ==> exists|n: int|
        0 <= n <= i && ran(chain, n) && sents(r.steps.take(v)) == sents((#[trigger] chain[n]).h3s.conn.ld.steps)
}

/// One poll more, from `chain[i - 1]`.
#[verifier::spinoff_prover]
proof fn lemma_rooms_poll(q: LdRun, o: int, chain: Seq<SpecQuicServer>, i: int, mad: u64, none: bool)
    requires
        0 < i,
        ran(chain, i - 1),
        0 <= o <= chain[i - 1].h3s.conn.ld.steps.len(),
        rooms_at(chain[i - 1].h3s.conn.ld, o, chain, i - 1),
        ld_polled(chain[i - 1].h3s.conn.ld, q, mad, none),
    ensures
        rooms_at(q, o, chain, i - 1),
{
    let p = chain[i - 1].h3s.conn.ld;
    reveal(rooms_at);
    assert(q.grew(p)) by {
        reveal(ld_polled);
    }
    assert forall|v: int| o <= v < q.steps.len() && makes_room((#[trigger] q.steps[v]).act) implies exists|n: int|
        0 <= n <= i - 1 && ran(chain, n) && sents(q.steps.take(v)) == sents((#[trigger] chain[n]).h3s.conn.ld.steps) by {
        reveal(LdRun::grew);
        let m = p.steps.len() as int;
        if v < m {
            assert(q.steps.take(m)[v] == p.steps[v]);
            assert(q.steps.take(v) =~= p.steps.take(v));
            let n = choose|n: int| 0 <= n <= i - 1 && ran(chain, n) && sents(p.steps.take(v)) == sents((#[trigger] chain[n]).h3s.conn.ld.steps);
            assert(0 <= n <= i - 1 && ran(chain, n));
        } else {
            lemma_polled_rooms(p, q, mad, none, v);
            assert(sents(q.steps.take(v)) == sents(chain[i - 1].h3s.conn.ld.steps));
        }
    }
}

/// ... along the chain.
#[verifier::spinoff_prover]
proof fn lemma_rooms_chain(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        rec_at(old.slots[c].q.h3s.conn, now),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain[i].h3s.conn.v_phase_spec() is Open ==> rec_at(chain[i].h3s.conn, now),
        ran(chain, i) ==> {
            &&& chain[i].h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld)
            &&& rooms_at(chain[i].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, chain, i)
        },
    decreases i,
{
    let q0 = old.slots[c].q;
    let o = q0.h3s.conn.ld.steps.len() as int;
    if i == 0 {
        quic::api_spec::ld_run::lemma_grew_refl(q0.h3s.conn.ld);
        reveal(rooms_at);
    } else {
        lemma_rooms_chain(old, c, now, new, chain, paths, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
        let (p, q) = (chain[i - 1], chain[i]);
        let e = new.hist[old.hist.len() + i - 1];
        lemma_rec_transmit(p, now, q, Some(paths[i - 1]), e->Sent_bytes);
        if q.h3s.conn.v_phase_spec() is Open || !quic::conn::only_close(last_dgram(q)) {
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, Some(paths[i - 1]), e->Sent_bytes);
            quic::api_spec::ld_run::lemma_grew_trans(q0.h3s.conn.ld, p.h3s.conn.ld, q.h3s.conn.ld);
            assert(p.h3s.conn.ld.steps.len() >= o) by {
                reveal(LdRun::grew);
            }
            lemma_rooms_poll(q.h3s.conn.ld, o, chain, i, p.h3s.conn.v_peer_mad_spec(), false);
            lemma_rooms_up(q.h3s.conn.ld, o, chain, i - 1, i);
        }
    }
}

/// Each datagram of a chain stays in the log.
proof fn lemma_chain_logged(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, n: int, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= n <= m <= new.hist.len() - old.hist.len(),
    ensures
        chain[n].h3s.conn.v_out_log().is_prefix_of(chain[m].h3s.conn.v_out_log()),
        chain[n].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + n,
        chain[m].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + m,
    decreases m - n,
{
    let k = new.hist.len() - old.hist.len();
    assert forall|j: int| 0 <= j < k implies #[trigger] sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, j) by {}
    lemma_chain_log(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, n);
    lemma_chain_log(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, m);
    let log = |v: int| chain[v].h3s.conn.v_out_log();
    if n == m {
        assert(log(n).take(log(n).len() as int) =~= log(n));
    } else {
        lemma_chain_logged(old, c, now, new, chain, paths, n, m - 1);
        lemma_chain_log(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, m - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, m - 1));
        lemma_sent_transmit(chain[m - 1], now, chain[m], Some(paths[m - 1]), ev_data(new.hist[old.hist.len() + m - 1]));
        assert(log(m).take(log(n).len() as int) =~= log(m - 1).take(log(n).len() as int));
    }
}

/// What state `n` of the chain had sent: what the life had, with the first `n` of the unit's datagrams.
#[verifier::spinoff_prover]
proof fn lemma_chain_count(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>, x: Rec,
    gs: Seq<Seq<nat>>, n: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.is_prefix_of(new.hist),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        conn_rec(new.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, now),
        rec_told(new.hist, a, x.r, x.addrs, x.n),
        0 <= n <= new.hist.len() - old.hist.len(),
        ran(chain, n),
    ensures
        sents(chain[n].h3s.conn.ld.steps).len() == flights(new.hist, a + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs).take(n)).len(),
{
    let (n0, q0, k) = (old.hist.len() as int, old.slots[c].q, new.hist.len() - old.hist.len());
    let xs = sent_acts(n0, q0, new.slots[c].q, k, gs);
    if n == 0 {
        reveal(conn_rec);
        assert(a + xs.take(0) =~= a);
        assert(a.take(a.len() as int) =~= a);
        assert(chain[0] == q0);
        assert(tied(sents(q0.h3s.conn.ld.steps), flights(new.hist, a), old.slots[c].addrs));
        reveal(tied);
    } else {
        crate::recovered::lemma_chain_rec(old, c, now, new, chain, paths, a, x, gs, n);
        let b = a + sent_acts(n0, q0, chain[n], n, gs);
        lemma_chain_logged(old, c, now, new, chain, paths, n, k);
        assert(new.slots[c].q == chain[k + 1]);
        if chain[k + 1] != chain[k] {
            lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        }
        assert(sent_acts(n0, q0, chain[n], n, gs) =~= xs.take(n)) by {
            let (lo, ln) = (chain[n].h3s.conn.v_out_log(), new.slots[c].q.h3s.conn.v_out_log());
            assert(ln == chain[k].h3s.conn.v_out_log());
            assert forall|v: int| 0 <= v < n implies #[trigger] sent_acts(n0, q0, chain[n], n, gs)[v] == xs[v] by {
                let w = q0.h3s.conn.v_out_log().len() + v;
                assert(ln.take(lo.len() as int)[w] == lo[w]);
            }
        }
        assert(b.take(b.len() as int) =~= b);
        assert(chain_rec(chain, old.slots[c].addrs, a.len() as int, x, n) == Rec { r: chain[n].h3s.conn.ld, addrs: old.slots[c].addrs, n: a.len() + n });
        assert(tied(sents(chain[n].h3s.conn.ld.steps), flights(new.hist, b), old.slots[c].addrs));
        reveal(tied);
    }
}

/// The poll of a chain in which step `v` of the history was taken.
proof fn lemma_poll_of(chain: Seq<SpecQuicServer>, v: int, n: int) -> (k: int)
    requires
        0 <= n < chain.len(),
        chain[0].h3s.conn.ld.steps.len() <= v < chain[n].h3s.conn.ld.steps.len(),
    ensures
        0 <= k < n,
        chain[k].h3s.conn.ld.steps.len() <= v < chain[k + 1].h3s.conn.ld.steps.len(),
    decreases n,
{
    if v < chain[n - 1].h3s.conn.ld.steps.len() {
        lemma_poll_of(chain, v, n - 1)
    } else {
        n - 1
    }
}

/// States `n` of an open connection's chain, up to the last: each open, and the last's history grew from its own.
proof fn lemma_chain_open(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, n: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= n <= new.hist.len() - old.hist.len() + 1,
    ensures
        chain[n].h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.ld.grew(chain[n].h3s.conn.ld),
    decreases new.hist.len() - old.hist.len() + 1 - n,
{
    let kk = new.hist.len() - old.hist.len();
    let r = new.slots[c].q.h3s.conn.ld;
    assert(chain[kk + 1] == new.slots[c].q);
    if n == kk + 1 {
        quic::api_spec::ld_run::lemma_grew_refl(r);
    } else {
        lemma_chain_open(old, c, now, new, chain, paths, n + 1);
        let (p, q) = (chain[n], chain[n + 1]);
        if n < kk {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, n));
            let e = new.hist[old.hist.len() + n];
            quictls::qsg::went::lemma_went_transmit(p, now, q, Some(paths[n]), ev_data(e));
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, Some(paths[n]), ev_data(e));
            assert(q.h3s.conn.ld.grew(p.h3s.conn.ld)) by {
                reveal(ld_polled);
            }
            quic::api_spec::ld_run::lemma_grew_trans(p.h3s.conn.ld, q.h3s.conn.ld, r);
        } else if p != q {
            quictls::qsg::went::lemma_went_transmit(p, now, q, None, Seq::empty());
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, None, Seq::empty());
            assert(q.h3s.conn.ld.grew(p.h3s.conn.ld)) by {
                reveal(ld_polled);
            }
            quic::api_spec::ld_run::lemma_grew_trans(p.h3s.conn.ld, q.h3s.conn.ld, r);
        }
    }
}

/// The poll that took step `v` of an open connection's transmit: it reports and fires nothing, and gives a lot up only where
/// it sends a datagram, before the first of its packets.
#[verifier::spinoff_prover]
proof fn lemma_step_poll(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, v: int) -> (n: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        chain[0].h3s.conn.ld.steps.len() <= v < new.slots[c].q.h3s.conn.ld.steps.len(),
    ensures
        0 <= n <= new.hist.len() - old.hist.len(),
        ran(chain, n),
        ({
            let r = new.slots[c].q.h3s.conn.ld;
            &&& !(r.steps[v].act is Acked) && !(r.steps[v].act is Lost) && !(r.steps[v].act is Pto)
            &&& r.steps[v].act is Evicted ==> n < new.hist.len() - old.hist.len() && sents(r.steps.take(v)) == sents(chain[n].h3s.conn.ld.steps)
        }),
{
    let (n0, kk) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let r = new.slots[c].q.h3s.conn.ld;
    assert(chain[kk + 1] == new.slots[c].q);
    let n = lemma_poll_of(chain, v, kk + 1);
    let (p, q) = (chain[n], chain[n + 1]);
    lemma_chain_open(old, c, now, new, chain, paths, n);
    lemma_chain_open(old, c, now, new, chain, paths, n + 1);
    if n < kk {
        assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, n));
        quictls::qsg::went::lemma_went_transmit(p, now, q, Some(paths[n]), ev_data(new.hist[n0 + n]));
    } else {
        quictls::qsg::went::lemma_went_transmit(p, now, q, None, Seq::empty());
    }
    assert(p.h3s.conn.ld.steps.len() >= chain[0].h3s.conn.ld.steps.len()) by {
        lemma_chain_grew(old, c, now, new, chain, paths, n);
        reveal(LdRun::grew);
    }
    assert(r.steps[v] == q.h3s.conn.ld.steps[v] && r.steps.take(v) =~= q.h3s.conn.ld.steps.take(v)) by {
        reveal(LdRun::grew);
        let z = q.h3s.conn.ld.steps;
        assert(r.steps.subrange(0, z.len() as int) == z);
        assert(r.steps.subrange(0, z.len() as int)[v] == r.steps[v]);
    }
    n
}

/// RFC 9002 §6.2.4: a transmit of an open connection gives a lot up only before the first packet of a datagram it sends.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_lots(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& r.grew(e)
            &&& crate::home_fired::lots_between(r, e.steps.len() as int, xs)
            &&& forall|v: int| e.steps.len() <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked) && !(r.steps[v].act is Lost) && !(r.steps[v].act is Pto)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let now = u->Transmit_now;
    let j = w.who[c];
    let (q0, n0, kk) = (old.slots[c].q, old.hist.len() as int, new.hist.len() - old.hist.len());
    let o = q0.h3s.conn.ld.steps.len() as int;
    let a = w.ls[j].acts;
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len()) by {
        reveal(crate::judged_run::unit_at);
        assert(old.slots.dom().contains(c));
    }
    assert(world_ok(old, w) && unit_ok(old, u, new) && unit_turn(old, u) && old.hist.is_prefix_of(new.hist)) by {
        reveal(crate::judged_run::unit_at);
    }
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_recs_at(h, cfg, run, units, i, c);
    let x = crate::recovered::recs_of(run, units, i)[j];
    assert(sent_ok(old, c, now, new) && now == old.last_now);
    assert(rec_at(q0.h3s.conn, now)) by {
        reveal(conn_rec);
    }
    let (chain0, paths0) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let x0 = (chain0, paths0);
    assert(sends_chain(old, c, now, new, x0.0, x0.1));
    let (chain, paths) = chain_of(old, c, now, new);
    let gs = unit_gens(old, c, now, new);
    let xs = sent_acts(n0, q0, new.slots[c].q, kk, gs);
    lemma_unit_sent_acts(h, cfg, run, units, i, c);
    assert(w2.ls[j].acts == a + xs);
    assert(w2.ls[j].acts.skip(a.len() as int) =~= xs);
    let r = new.slots[c].q.h3s.conn.ld;
    assert(chain[0] == q0);
    lemma_chain_open(old, c, now, new, chain, paths, 0);
    lemma_chain_count(old, c, now, new, chain, paths, a, x, gs, 0);
    assert forall|v: int| o <= v < r.steps.len() implies {
        &&& !((#[trigger] r.steps[v]).act is Acked) && !(r.steps[v].act is Lost) && !(r.steps[v].act is Pto)
        &&& r.steps[v].act is Evicted ==> exists|m: int| 0 <= m < xs.len() && crate::home_fired::cnt(r, v) - crate::home_fired::cnt(r, o) == #[trigger] marks_in(xs, true, m)
    } by {
        let n = lemma_step_poll(old, c, now, new, chain, paths, v);
        if r.steps[v].act is Evicted {
            lemma_chain_count(old, c, now, new, chain, paths, a, x, gs, n);
            lemma_flights_cat(new.hist, a, xs.take(n));
            lemma_flights_marks(new.hist, xs, n);
            assert(a + xs.take(0) =~= a);
            assert(crate::home_fired::cnt(r, o) == sents(q0.h3s.conn.ld.steps).len()) by {
                reveal(LdRun::grew);
                lemma_chain_grew(old, c, now, new, chain, paths, kk + 1);
                assert(r.steps.take(o) =~= q0.h3s.conn.ld.steps);
            }
        }
    }
    assert(r.grew(q0.h3s.conn.ld)) by {
        lemma_chain_grew(old, c, now, new, chain, paths, kk + 1);
    }
}

/// The history of each state of an open connection's chain grew from the first's.
proof fn lemma_chain_grew(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, n: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= n <= new.hist.len() - old.hist.len() + 1,
    ensures
        chain[n].h3s.conn.ld.grew(chain[0].h3s.conn.ld),
    decreases n,
{
    let kk = new.hist.len() - old.hist.len();
    if n == 0 {
        quic::api_spec::ld_run::lemma_grew_refl(chain[0].h3s.conn.ld);
    } else {
        lemma_chain_grew(old, c, now, new, chain, paths, n - 1);
        lemma_chain_open(old, c, now, new, chain, paths, n - 1);
        lemma_chain_open(old, c, now, new, chain, paths, n);
        let (p, q) = (chain[n - 1], chain[n]);
        if n - 1 < kk {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, n - 1));
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, Some(paths[n - 1]), ev_data(new.hist[old.hist.len() + n - 1]));
        } else if p != q {
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, None, Seq::empty());
        }
        if p != q {
            assert(q.h3s.conn.ld.grew(p.h3s.conn.ld)) by {
                reveal(ld_polled);
            }
            quic::api_spec::ld_run::lemma_grew_trans(chain[0].h3s.conn.ld, p.h3s.conn.ld, q.h3s.conn.ld);
        }
    }
}

/// The history of a transmit of an open connection made room only between its datagrams: `r` is that of a connection still open after it,
/// or of the state `chain[k]`.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_rooms(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, r: LdRun, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (old, new) = (run[i], run[i + 1]);
            let chain = chain_of(old, c, units[i]->Transmit_now, new).0;
            let kk = new.hist.len() - old.hist.len();
            ||| new.slots[c].q.h3s.conn.v_phase_spec() is Open && r == new.slots[c].q.h3s.conn.ld && k == kk
            ||| 0 <= k <= kk && ran(chain, k) && r == chain[k].h3s.conn.ld
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            rooms_between(h, r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], xs.take(k))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let now = u->Transmit_now;
    let j = w.who[c];
    let (q0, n0, kk) = (old.slots[c].q, old.hist.len() as int, new.hist.len() - old.hist.len());
    let o = q0.h3s.conn.ld.steps.len() as int;
    let a = w.ls[j].acts;
    let b = whole_of(run, units, i)[j];
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len()) by {
        reveal(crate::judged_run::unit_at);
        assert(old.slots.dom().contains(c));
    }
    assert(world_ok(old, w) && unit_ok(old, u, new) && unit_turn(old, u) && old.hist.is_prefix_of(new.hist)) by {
        reveal(crate::judged_run::unit_at);
    }
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_recs_at(h, cfg, run, units, i, c);
    let x = crate::recovered::recs_of(run, units, i)[j];
    assert(sent_ok(old, c, now, new) && now == old.last_now);
    assert(rec_at(q0.h3s.conn, now)) by {
        reveal(conn_rec);
    }
    let (chain0, paths0) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let x0 = (chain0, paths0);
    assert(sends_chain(old, c, now, new, x0.0, x0.1));
    let (chain, paths) = chain_of(old, c, now, new);
    let gs = unit_gens(old, c, now, new);
    let xs = sent_acts(n0, q0, new.slots[c].q, kk, gs);
    lemma_unit_sent_acts(h, cfg, run, units, i, c);
    assert(w2.ls[j].acts == a + xs);
    assert(w2.ls[j].acts.skip(a.len() as int) =~= xs);
    // the states that made the room
    assert(rooms_at(r, o, chain, k)) by {
        if ran(chain, k) && r == chain[k].h3s.conn.ld {
            lemma_rooms_chain(old, c, now, new, chain, paths, k);
        } else {
            lemma_rooms_chain(old, c, now, new, chain, paths, kk);
            let (p, q) = (chain[kk], chain[kk + 1]);
            assert(q == new.slots[c].q);
            if p != q {
                lemma_rec_transmit(p, now, q, None, Seq::empty());
                quictls::qsg::polls::lemma_polls_transmit(p, now, q, None, Seq::empty());
                assert(ld_polled(p.h3s.conn.ld, q.h3s.conn.ld, p.h3s.conn.v_peer_mad_spec(), true));
                assert(p.h3s.conn.ld.steps.len() >= o) by {
                    reveal(LdRun::grew);
                }
                lemma_rooms_poll(q.h3s.conn.ld, o, chain, kk + 1, p.h3s.conn.v_peer_mad_spec(), true);
            }
        }
    }
    crate::home_pto::lemma_view_in(h, cfg, run, units, i + 1);
    lemma_whole_flights_at(h, cfg, run, units, i, j);
    lemma_rooms_counted(h, old, c, now, new, chain, paths, w2, j, a, b, x, gs, r, o, k);
}

/// The same, each state said by what it had sent.
#[verifier::spinoff_prover]
proof fn lemma_rooms_counted(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, w2: World, j: int,
    a: Seq<Act>, b: Seq<Act>, x: Rec, gs: Seq<Seq<nat>>, r: LdRun, o: int, k: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        world_ok(new, w2),
        0 <= j < w2.ls.len(),
        w2.ls[j].acts == a + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        conn_rec(new.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, now),
        rec_told(new.hist, a, x.r, x.addrs, x.n),
        flights(h, b) == flights(h, a),
        0 <= k <= new.hist.len() - old.hist.len(),
        rooms_at(r, o, chain, k),
    ensures
        rooms_between(h, r, o, b, sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs).take(k)),
{
    let kk = new.hist.len() - old.hist.len();
    let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, kk, gs);
    reveal(rooms_at);
    reveal(rooms_between);
    assert forall|v: int| o <= v < r.steps.len() && makes_room((#[trigger] r.steps[v]).act) implies exists|n: int|
        0 <= n <= xs.take(k).len() && sents(r.steps.take(v)).len() == (#[trigger] flights(h, b + xs.take(k).take(n))).len() by {
        let n = choose|n: int| 0 <= n <= k && ran(chain, n) && sents(r.steps.take(v)) == sents((#[trigger] chain[n]).h3s.conn.ld.steps);
        lemma_chain_count(old, c, now, new, chain, paths, a, x, gs, n);
        let zs = a + xs.take(n);
        assert(w2.ls[j].acts.take(a.len() + n) =~= zs);
        crate::home_end::lemma_ends_flights(new, w2, h, j, a.len() + n);
        lemma_flights_cat(h, a, xs.take(n));
        lemma_flights_cat(h, b, xs.take(n));
        assert(flights(h, b + xs.take(n)) == flights(new.hist, zs));
        assert(xs.take(k).take(n) =~= xs.take(n));
    }
}

/// ... of a connection still open after it: all the unit's datagrams.
#[verifier::spinoff_prover]
pub proof fn lemma_open_rooms(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            rooms_between(h, run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], xs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let k = new.hist.len() - old.hist.len();
    assert(old.hist.is_prefix_of(new.hist)) by {
        crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
        reveal(crate::judged_run::unit_at);
    }
    lemma_unit_rooms(h, cfg, run, units, i, c, new.slots[c].q.h3s.conn.ld, k);
    lemma_unit_sent_acts(h, cfg, run, units, i, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(xs =~= sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, k, unit_gens(old, c, u->Transmit_now, new)));
    assert(xs.take(k) =~= xs);
}

/// The transmit unit's datagrams, as the acts it added to its life.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_sent_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            w2.ls[j].acts == w.ls[j].acts + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), unit_gens(old, c, u->Transmit_now, new))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    reveal(moved_next);
    reveal(acts_next);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let k = new.hist.len() - old.hist.len();
    let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, k, unit_gens(old, c, u->Transmit_now, new));
    let v = acts_next(old, u, new, w);
    assert(v == moved_next(old, u, new, w));
    assert(v == sent_next(old, new, w, c, u->Transmit_now));
    assert(v == touched(old, new, w, c, xs));
    assert(v.ls =~= w.ls.update(w.who[c], more(w.ls[w.who[c]], xs)));
}

/// What the life had sent before the unit, as its connection's history has it.
#[verifier::spinoff_prover]
proof fn lemma_recs_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
    ensures
        ({
            let (old, new) = (run[i], run[i + 1]);
            let w = led_of(run, units, i).0;
            let j = w.who[c];
            let a = w.ls[j].acts;
            let x = crate::recovered::recs_of(run, units, i)[j];
            &&& conn_rec(new.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now)
            &&& rec_told(new.hist, a, x.r, x.addrs, x.n)
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[i], run[i + 1]);
    let w = led_of(run, units, i).0;
    let j = w.who[c];
    let a = w.ls[j].acts;
    let xs = crate::recovered::recs_of(run, units, i);
    assert(crate::recovered::recs_are(old.hist, w.ls, xs)) by {
        crate::wrote::lemma_wrote_upto(h, cfg, run, units, i);
        reveal(crate::wrote::led_at);
    }
    assert(world_ok(old, w) && recs_told(old, w) && old.hist.is_prefix_of(new.hist)) by {
        crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
        reveal(crate::judged_run::unit_at);
    }
    assert(conn_rec(old.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now));
    assert(rec_told(old.hist, a, xs[j].r, xs[j].addrs, xs[j].n)) by {
        reveal(crate::recovered::recs_are);
    }
    assert(unsent(a, a)) by {
        assert(a.take(a.len() as int) =~= a);
    }
    lemma_owned_in(old, w, j);
    lemma_told_on(old.hist, new.hist, a, a, xs[j].r, xs[j].addrs, xs[j].n);
    lemma_conn_rec_on(old.hist, new.hist, a, a, old.slots[c].q, old.slots[c].q, old.slots[c].addrs, old.slots[c].addrs, old.last_now, old.last_now);
}

/// The whole life before the unit sent what the life did.
proof fn lemma_whole_flights_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        flights(h, whole_of(run, units, i)[j]) == flights(h, led_of(run, units, i).0.ls[j].acts),
{
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_whole_flights(h, led_of(run, units, i).0.ls, whole_of(run, units, i), j);
}

/// Every state the room was made at up to `i` is one up to `k`.
proof fn lemma_rooms_up(r: LdRun, o: int, chain: Seq<SpecQuicServer>, i: int, k: int)
    requires
        rooms_at(r, o, chain, i),
        i <= k,
    ensures
        rooms_at(r, o, chain, k),
{
    reveal(rooms_at);
    assert forall|v: int| o <= v < r.steps.len() && makes_room((#[trigger] r.steps[v]).act) implies exists|n: int|
        0 <= n <= k && ran(chain, n) && sents(r.steps.take(v)) == sents((#[trigger] chain[n]).h3s.conn.ld.steps) by {
        let n = choose|n: int| 0 <= n <= i && ran(chain, n) && sents(r.steps.take(v)) == sents((#[trigger] chain[n]).h3s.conn.ld.steps);
        assert(0 <= n <= k);
    }
}

} // verus!
