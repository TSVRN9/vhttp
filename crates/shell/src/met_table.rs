//! The invariant of a connection's whole table against the acts of its life (row mm-rec-paths): each path's history is told by
//! the acts (`met_paths::met_told`), and every send went to the address of a path of the table. So a path that joins, at an
//! address no path had (none is ever evicted), starts told: nothing was sent there.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::no_drop;
use crate::chal_went::sendish;
use crate::master::*;
use crate::met_paths::{asked_pairs, met_told};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::strip::is_rec;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
use quic::api_spec::ld_run::LdRun;
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{paths_step, PathWhy};
use quic::path::{Paths, SpecPath};

verus! {

/// Every send of `a` went to an address of `m`.
pub open spec fn sends_home(h: Seq<Ev>, a: Seq<Act>, m: Map<PathId, Addr>) -> bool {
    forall|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Sent ==> m.contains_value(ev_peer(h[a[n]->Sent_at]))
}

/// The table `p`, its paths at the addresses `m`, against the acts `a`.
pub open spec fn table_told(h: Seq<Ev>, a: Seq<Act>, p: Paths, m: Map<PathId, Addr>) -> bool {
    &&& p.wf()
    &&& no_drop(a)
    &&& addrs_apart(m)
    &&& forall|q: PathId| #[trigger] p.has(q) <==> m.contains_key(q)
    &&& forall|q: PathId| #[trigger] m.contains_key(q) ==> met_told(h, a, p.path(q), m[q])
    &&& sends_home(h, a, m)
}

/// Nothing was sent to an address that no path has.
pub proof fn lemma_sends_none(h: Seq<Ev>, a: Seq<Act>, m: Map<PathId, Addr>, x: Addr)
    requires
        sends_home(h, a, m),
        !m.contains_value(x),
    ensures
        asks_sent_to(h, a, x) == Seq::<(Seq<u8>, bool)>::empty(),
    decreases a.len(),
{
    if a.len() > 0 {
        let d = a.drop_last();
        assert(sends_home(h, d, m)) by {
            assert forall|n: int| 0 <= n < d.len() && (#[trigger] d[n]) is Sent implies m.contains_value(ev_peer(h[d[n]->Sent_at])) by {
                assert(d[n] == a[n]);
            }
        }
        lemma_sends_none(h, d, m, x);
        assert(a.last() == a[a.len() - 1]);
        assert(asks_sent_to(h, a, x) =~= asks_sent_to(h, d, x));
    }
}

/// So a path with no history yet is told there.
pub proof fn lemma_met_fresh(h: Seq<Ev>, a: Seq<Act>, m: Map<PathId, Addr>, y: SpecPath, x: Addr)
    requires
        sends_home(h, a, m),
        !m.contains_value(x),
        y.amp_trace.len() == 0,
    ensures
        met_told(h, a, y, x),
{
    lemma_sends_none(h, a, m, x);
    assert forall|n: int| 0 <= n <= a.len() implies #[trigger] asks_sent_to(h, a.take(n), x).len() == 0 by {
        let d = a.take(n);
        assert(sends_home(h, d, m)) by {
            assert forall|k: int| 0 <= k < d.len() && (#[trigger] d[k]) is Sent implies m.contains_value(ev_peer(h[d[k]->Sent_at])) by {
                assert(d[k] == a[k]);
            }
        }
        lemma_sends_none(h, d, m, x);
    }
    let t = y.amp_trace;
    assert(t =~= Seq::<quic::amp::AmpEv>::empty());
    assert(asked_pairs(t) =~= Seq::empty());
    assert(quic::api_spec::path_run::run_may(t));
    assert(quic::api_spec::path_met::none_replaced(t));
    reveal(met_told);
}

/// Acts that send nothing and forget nothing keep the table told, whatever they add.
proof fn lemma_table_acts(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, p: Paths, m: Map<PathId, Addr>, now: u64)
    requires
        table_told(h, a, p, m),
        forall|k: int| 0 <= k < ys.len() ==> sendish(h, #[trigger] ys[k], now) && !(ys[k] is Sent),
    ensures
        table_told(h, a + ys, p, m),
{
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies met_told(h, a + ys, p.path(q), m[q]) by {
        crate::met_chain::lemma_met_steps(h, a, ys, p.path(q), m[q], now);
    }
    let b = a + ys;
    assert(no_drop(b)) by {
        assert forall|n: int| 0 <= n < b.len() implies !((#[trigger] b[n]) is Dropped) by {
            if n >= a.len() {
                assert(b[n] == ys[n - a.len()]);
                assert(sendish(h, ys[n - a.len()], now));
            } else {
                assert(b[n] == a[n]);
            }
        }
    }
    assert(sends_home(h, b, m)) by {
        assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Sent implies m.contains_value(ev_peer(h[b[n]->Sent_at])) by {
            if n >= a.len() {
                assert(b[n] == ys[n - a.len()]);
                assert(sendish(h, ys[n - a.len()], now));
            } else {
                assert(b[n] == a[n]);
            }
        }
    }
}

/// A timer unit: its step of the table and then its acts.
pub proof fn lemma_table_timer(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, p: Paths, p2: Paths, m: Map<PathId, Addr>, pto_us: u64, t: u64,
    rand: Seq<u8>, now: u64)
    requires
        table_told(h, a, p, m),
        paths_step(p, p2, PathWhy::Timer(pto_us), t, rand),
        p2.wf(),
        forall|q: PathId| #[trigger] p2.has(q) == p.has(q),
        forall|k: int| 0 <= k < ys.len() ==> sendish(h, #[trigger] ys[k], now) && !(ys[k] is Sent),
    ensures
        table_told(h, a + ys, p2, m),
{
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies met_told(h, a, p2.path(q), m[q]) by {
        assert(p.has(q));
        assert(p2.has(q) == p.has(q));
        crate::met_timer::lemma_met_timer(h, a, p, p2, q, m[q], pto_us, t, rand);
    }
    assert(table_told(h, a, p2, m)) by {
        assert forall|q: PathId| #[trigger] p2.has(q) <==> m.contains_key(q) by {
            assert(p2.has(q) == p.has(q));
        }
    }
    lemma_table_acts(h, a, ys, p2, m, now);
}

/// A transmit unit: each poll along `sent_ok`'s chain, and recovery's acts between.
#[verifier::spinoff_prover]
pub proof fn lemma_table_transmit(h: Seq<Ev>, a: Seq<Act>, s0: SpecSlot, now: u64, n0: int, chain: Seq<SpecQuicServer>, paths: Seq<PathId>,
    xs: Seq<Act>, r: LdRun, o: int)
    requires
        a.len() > 0,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now),
        chain.len() > xs.len(),
        chain[0] == s0.q,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v])->Sent_at == n0 + v && xs[v]->Sent_ps == chain[v + 1].h3s.conn.v_out_log().last().packets,
        forall|v: int| 0 <= v < xs.len() ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, v),
        table_told(h, a, s0.q.h3s.conn.paths.paths, s0.addrs),
        s0.addrs.dom().len() > 0,
    ensures
        table_told(h, weave(r, s0.addrs, true, o, a, xs, xs.len() as int), chain[xs.len() as int].h3s.conn.paths.paths, s0.addrs),
{
    let (m, i) = (s0.addrs, xs.len() as int);
    let c = weave(r, m, true, o, a, xs, i);
    let p = chain[i].h3s.conn.paths.paths;
    let q0 = m.dom().choose();
    assert(m.contains_key(q0)) by {
        assert(!(m.dom() =~= Set::<PathId>::empty()));
    }
    assert(s0.q.h3s.conn.paths.paths.has(q0));
    crate::met_chain::lemma_met_chain(h, a, s0, now, n0, chain, paths, xs, r, o, i, q0);
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies met_told(h, c, p.path(q), m[q]) by {
        assert(s0.q.h3s.conn.paths.paths.has(q));
        crate::met_chain::lemma_met_chain(h, a, s0, now, n0, chain, paths, xs, r, o, i, q);
    }
    lemma_home_weave(h, a, s0, now, n0, chain, paths, xs, r, o, i);
    if i > 0 {
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        assert(transmit_step(chain[i - 1], now, chain[i], Some(paths[i - 1]), h[n0 + (i - 1)]->Sent_bytes));
        assert(trs_lawful(chain[i].h3s.conn)) by {
            reveal(transmit_step);
            reveal(quictls::api_spec::qs_step::both_kept);
        }
        assert(p.wf()) by {
            reveal(trs_lawful);
        }
    }
}

/// The sends of a transmit go to the paths' addresses.
proof fn lemma_home_weave(h: Seq<Ev>, a: Seq<Act>, s0: SpecSlot, now: u64, n0: int, chain: Seq<SpecQuicServer>, paths: Seq<PathId>,
    xs: Seq<Act>, r: LdRun, o: int, i: int)
    requires
        a.len() > 0,
        sends_home(h, a, s0.addrs),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now),
        chain.len() > xs.len(),
        chain[0] == s0.q,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v])->Sent_at == n0 + v,
        forall|v: int| 0 <= v < xs.len() ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, v),
        forall|q: PathId| #[trigger] s0.q.h3s.conn.paths.paths.has(q) <==> s0.addrs.contains_key(q),
        0 <= i <= xs.len(),
    ensures
        sends_home(h, weave(r, s0.addrs, true, o, a, xs, i), s0.addrs),
        weave(r, s0.addrs, true, o, a, xs, i).len() > 0,
        forall|q: PathId| #[trigger] chain[i].h3s.conn.paths.paths.has(q) <==> s0.addrs.contains_key(q),
    decreases i,
{
    let m = s0.addrs;
    if i == 0 {
        lemma_home_join(h, a, r, m, o, stop(r, true, o, xs, 0), now);
    } else {
        let v = i - 1;
        lemma_home_weave(h, a, s0, now, n0, chain, paths, xs, r, o, v);
        let c = weave(r, m, true, o, a, xs, v);
        let s = xs[v];
        assert(s is Sent && s->Sent_at == n0 + v);
        assert(sent_at(h, n0, s0, now, paths, chain, v));
        let u = paths[v];
        let bytes = h[n0 + v]->Sent_bytes;
        let (sc, dg) = crate::chal_poll::lemma_send_open(chain[v], now, chain[i], u, bytes);
        assert forall|q: PathId| #[trigger] chain[i].h3s.conn.paths.paths.has(q) <==> m.contains_key(q) by {
            assert(sc.paths.paths == chain[v].h3s.conn.paths.paths);
            assert(chain[v].h3s.conn.paths.paths.has(q) <==> m.contains_key(q));
        }
        assert(chain[v].h3s.conn.paths.paths.has(u)) by {
            reveal(transmit_step);
        }
        assert(m.contains_key(u));
        assert(!is_rec(s) && moved(c, s) == s);
        let d = c.push(s);
        assert(sends_home(h, d, m)) by {
            assert forall|n: int| 0 <= n < d.len() && (#[trigger] d[n]) is Sent implies m.contains_value(ev_peer(h[d[n]->Sent_at])) by {
                if n < c.len() {
                    assert(d[n] == c[n]);
                } else {
                    assert(d[n] == s);
                }
            }
        }
        lemma_home_join(h, d, r, m, stop(r, true, o, xs, v), stop(r, true, o, xs, i), now);
    }
}

/// Recovery's acts send nothing.
proof fn lemma_home_join(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, i: int, j: int, now: u64)
    requires
        a.len() > 0,
        sends_home(h, a, m),
    ensures
        sends_home(h, join(a, run_acts(r, m, i, j)), m),
        join(a, run_acts(r, m, i, j)).len() > 0,
{
    let ys = run_acts(r, m, i, j);
    crate::chal_went::lemma_run_sendish(h, r, m, i, j, 0);
    crate::chal_went::lemma_run_sendish(h, r, m, i, j, 1);
    let b = a + ys;
    assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Sent implies m.contains_value(ev_peer(h[b[n]->Sent_at])) by {
        if n >= a.len() {
            assert(b[n] == ys[n - a.len()]);
            assert(sendish(h, ys[n - a.len()], 0) && sendish(h, ys[n - a.len()], 1));
        } else {
            assert(b[n] == a[n]);
        }
    }
}

} // verus!
