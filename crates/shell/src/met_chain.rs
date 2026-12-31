//! `met_paths::met_told` over a whole `Transmit` unit (row mm-rec-paths): send by send along `sent_ok`'s chain, beside
//! `chal_sends`. The poll that wrote a datagram on the path gave its history the datagram's challenge
//! (`met_sends::lemma_met_sent`); one on another path sent the path's address nothing, and neither do recovery's acts
//! between the sends (`met_sends::lemma_met_other`).

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::no_drop;
use crate::chal_went::{sendish, went};
use crate::master::*;
use crate::met_paths::met_told;
use crate::met_sends::{lemma_met_other, lemma_met_sent, polled};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::strip::is_rec;
use crate::woven::*;
use crate::ConnId;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::{PathId, MAX_DATAGRAM};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frames, paths_sent, tr};
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;

verus! {

/// Recovery's acts after `a` send and forget nothing, so they keep it.
pub proof fn lemma_met_steps(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, y: quic::path::SpecPath, x: Addr, now: u64)
    requires
        met_told(h, a, y, x),
        no_drop(a),
        forall|k: int| 0 <= k < ys.len() ==> sendish(h, #[trigger] ys[k], now) && !(ys[k] is Sent),
    ensures
        met_told(h, a + ys, y, x),
        no_drop(a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let d = ys.drop_last();
        assert forall|k: int| 0 <= k < d.len() implies sendish(h, #[trigger] d[k], now) && !(d[k] is Sent) by {
            assert(d[k] == ys[k]);
        }
        lemma_met_steps(h, a, d, y, x, now);
        let s = ys.last();
        assert(sendish(h, ys[ys.len() - 1], now) && !(s is Sent));
        lemma_met_other(h, a + d, s, y, x);
        assert((a + d).push(s) =~= a + ys);
        assert forall|n: int| 0 <= n < (a + ys).len() implies !((#[trigger] (a + ys)[n]) is Dropped) by {
            if n < (a + d).len() {
                assert((a + ys)[n] == (a + d)[n]);
            }
        }
    }
}

/// ... as `woven` puts them.
proof fn lemma_met_run(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, i: int, j: int, y: quic::path::SpecPath, x: Addr, now: u64)
    requires
        met_told(h, a, y, x),
        no_drop(a),
        a.len() > 0,
    ensures
        met_told(h, join(a, run_acts(r, m, i, j)), y, x),
        no_drop(join(a, run_acts(r, m, i, j))),
{
    let ys = run_acts(r, m, i, j);
    crate::chal_went::lemma_run_sendish(h, r, m, i, j, 0);
    crate::chal_went::lemma_run_sendish(h, r, m, i, j, 1);
    assert forall|k: int| 0 <= k < ys.len() implies sendish(h, #[trigger] ys[k], 0) && !(ys[k] is Sent) by {
        assert(sendish(h, ys[k], 0) && sendish(h, ys[k], 1));
    }
    lemma_met_steps(h, a, ys, y, x, 0);
}

/// One datagram of the unit, of one path the table holds.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_met_one(h: Seq<Ev>, a: Seq<Act>, s: Act, c: SpecQuicServer, now: u64, d: SpecQuicServer, v: PathId, bytes: Seq<u8>,
    m: Map<PathId, Addr>, p: PathId)
    requires
        transmit_step(c, now, d, Some(v), bytes),
        bytes.len() <= MAX_DATAGRAM,
        s matches Act::Sent { at, ps, .. } && ps == d.h3s.conn.v_out_log().last().packets && ev_peer(h[at]) == m[v] && ev_data(h[at]) == bytes,
        m.contains_key(v),
        m.contains_key(p),
        addrs_apart(m),
        no_drop(a),
        c.h3s.conn.paths.paths.has(p),
        met_told(h, a, c.h3s.conn.paths.paths.path(p), m[p]),
    ensures
        met_told(h, a.push(s), d.h3s.conn.paths.paths.path(p), m[p]),
        no_drop(a.push(s)),
        d.h3s.conn.paths.paths.has(p),
        trs_lawful(d.h3s.conn),
{
    let (sc, dg) = crate::chal_poll::lemma_send_open(c, now, d, v, bytes);
    assert(trs_lawful(c.h3s.conn) && trs_lawful(d.h3s.conn)) by {
        reveal(transmit_step);
        reveal(quictls::api_spec::qs_step::both_kept);
    }
    assert(c.h3s.conn.paths.paths.wf() && d.h3s.conn.paths.paths.wf()) by {
        reveal(trs_lawful);
    }
    crate::sent_known::lemma_step_len(c, now, d, v, bytes);
    let (pa, pb) = (c.h3s.conn.paths.paths, d.h3s.conn.paths.paths);
    assert(pb.has(p));
    lemma_at(pa, p);
    lemma_at(pb, p);
    assert(no_drop(a.push(s))) by {
        assert forall|n: int| 0 <= n < a.push(s).len() implies !((#[trigger] a.push(s)[n]) is Dropped) by {
            if n < a.len() {
                assert(a.push(s)[n] == a[n]);
            }
        }
    }
    let (y, y2) = (pa.path(p), pb.path(p));
    reveal(paths_sent);
    if p == v {
        assert(quic::api_spec::path_heard::tr_grew(tr(pa, v), tr(pb, v)));
        let n = bytes.len();
        let fs = path_frames(dg);
        assert(polled(h, s, y.amp_trace, y2.amp_trace, m[p], fs, n, d.h3s.conn.now));
        assert(quic::api_spec::path_run::run_may(y2.amp_trace)) by {
            reveal(quic::api_spec::path_run::path_ran);
        }
        lemma_met_sent(h, a, s, y, y2, m[p], fs, n, d.h3s.conn.now);
    } else {
        assert(m[v] != m[p]);
        assert(tr(pb, p) == tr(pa, p));
        lemma_met_other(h, a, s, y, m[p]);
        lemma_same_trace(h, a.push(s), y, y2, m[p]);
    }
}

/// A poll keeps the tables well formed.
pub(crate) proof fn lemma_trs(c: SpecQuicServer, now: u64, d: SpecQuicServer, v: PathId, bytes: Seq<u8>)
    requires
        transmit_step(c, now, d, Some(v), bytes),
    ensures
        c.h3s.conn.paths.paths.wf(),
        d.h3s.conn.paths.paths.wf(),
{
    assert(trs_lawful(c.h3s.conn) && trs_lawful(d.h3s.conn)) by {
        reveal(transmit_step);
        reveal(quictls::api_spec::qs_step::both_kept);
    }
    reveal(trs_lawful);
}

/// A path held in a table that is well formed has its history in the table's, and is as its history says.
pub(crate) proof fn lemma_at(ps: quic::path::Paths, p: PathId)
    requires
        ps.wf(),
        ps.has(p),
    ensures
        tr(ps, p) == ps.path(p).amp_trace,
        quic::path::path_ok(ps.path(p)),
{
    ps.lemma_wf();
    assert(ps.ever(p));
}

/// What the acts have of a path goes by its history alone.
pub(crate) proof fn lemma_same_trace(h: Seq<Ev>, a: Seq<Act>, y: quic::path::SpecPath, y2: quic::path::SpecPath, x: Addr)
    requires
        met_told(h, a, y, x),
        y2.amp_trace == y.amp_trace,
    ensures
        met_told(h, a, y2, x),
{
    reveal(met_told);
}

/// The chain's states up to the `i`th, against the acts woven up to there.
#[verifier::spinoff_prover]
pub proof fn lemma_met_chain(h: Seq<Ev>, b: Seq<Act>, s0: SpecSlot, now: u64, n0: int, chain: Seq<SpecQuicServer>, paths: Seq<PathId>,
    xs: Seq<Act>, r: LdRun, o: int, i: int, p: PathId)
    requires
        b.len() > 0,
        no_drop(b),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now),
        chain.len() > xs.len(),
        chain[0] == s0.q,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v])->Sent_at == n0 + v && xs[v]->Sent_ps == chain[v + 1].h3s.conn.v_out_log().last().packets,
        forall|v: int| 0 <= v < xs.len() ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, v),
        0 <= i <= xs.len(),
        addrs_apart(s0.addrs),
        forall|q: PathId| #[trigger] s0.q.h3s.conn.paths.paths.has(q) <==> s0.addrs.contains_key(q),
        s0.q.h3s.conn.paths.paths.has(p),
        met_told(h, b, s0.q.h3s.conn.paths.paths.path(p), s0.addrs[p]),
    ensures
        met_told(h, weave(r, s0.addrs, true, o, b, xs, i), chain[i].h3s.conn.paths.paths.path(p), s0.addrs[p]),
        no_drop(weave(r, s0.addrs, true, o, b, xs, i)),
        weave(r, s0.addrs, true, o, b, xs, i).len() > 0,
        chain[i].h3s.conn.paths.paths.has(p),
        forall|q: PathId| #[trigger] chain[i].h3s.conn.paths.paths.has(q) <==> s0.addrs.contains_key(q),
    decreases i,
{
    let m = s0.addrs;
    assert(m.contains_key(p));
    if i == 0 {
        lemma_met_run(h, b, r, m, o, stop(r, true, o, xs, 0), s0.q.h3s.conn.paths.paths.path(p), m[p], now);
        assert(weave(r, m, true, o, b, xs, 0) == join(b, run_acts(r, m, o, stop(r, true, o, xs, 0))));
    } else {
        let v = i - 1;
        lemma_met_chain(h, b, s0, now, n0, chain, paths, xs, r, o, v, p);
        let a = weave(r, m, true, o, b, xs, v);
        let s = xs[v];
        assert(s is Sent && s->Sent_at == n0 + v);
        assert(sent_at(h, n0, s0, now, paths, chain, v));
        let u = paths[v];
        lemma_keys_step(chain[v], now, chain[i], u, h[n0 + v]->Sent_bytes);
        assert(chain[i].h3s.conn.paths.paths.has(p));
        lemma_met_one(h, a, s, chain[v], now, chain[i], u, h[n0 + v]->Sent_bytes, m, p);
        assert(!is_rec(s) && moved(a, s) == s);
        let c = a.push(s);
        lemma_met_run(h, c, r, m, stop(r, true, o, xs, v), stop(r, true, o, xs, i), chain[i].h3s.conn.paths.paths.path(p), m[p], now);
        assert(weave(r, m, true, o, b, xs, i) == join(put(a, s), run_acts(r, m, stop(r, true, o, xs, v), stop(r, true, o, xs, i))));
    }
}

/// A send keeps the table's paths.
pub(crate) proof fn lemma_keys_step(c: SpecQuicServer, now: u64, d: SpecQuicServer, v: PathId, bytes: Seq<u8>)
    requires
        transmit_step(c, now, d, Some(v), bytes),
    ensures
        forall|q: PathId| #[trigger] d.h3s.conn.paths.paths.has(q) == c.h3s.conn.paths.paths.has(q),
{
    let (s, dg) = crate::chal_poll::lemma_send_open(c, now, d, v, bytes);
    assert forall|q: PathId| #[trigger] d.h3s.conn.paths.paths.has(q) == c.h3s.conn.paths.paths.has(q) by {
        assert(s.paths.paths == c.h3s.conn.paths.paths);
    }
}

} // verus!
