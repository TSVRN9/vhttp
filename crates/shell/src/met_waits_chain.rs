//! `met_waits::waits_placed` along a transmit's chain of polls (`met_chain`): each challenge a poll sends goes in the act of
//! that poll, and the wait the act gives it is the one the connection timed it with (`chal_unit::lemma_send_wait`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_poll::kept_on;
use crate::chal_unit::{all_sent, starts, told_at};
use crate::chal_went::{sendish, settled_on, went};
use crate::master::*;
use crate::met_paths::met_told;
use crate::met_waits::waits_placed;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::ld_run::LdRun;
use quic::api_spec::conn_paths::{conn_chal_pto, conn_paths_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{asked_pto, frame_out, paths_sent, tr};
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::{PathId, SpecOutDatagram};
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Each challenge the datagram added to the history of its path has the wait its act gives it.
#[verifier::spinoff_prover]
proof fn lemma_new_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, x: Act, q0: SpecQuicServer, c: SpecQuicServer, now: u64,
    d: SpecQuicServer, v: PathId, m: Map<PathId, Addr>, sc: SpecConn, dg: SpecOutDatagram)
    requires
        starts(h, cfg, l, b, q0, m, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        went(h, b, a, now),
        told_at(h, cfg, l, a, q0, c, m, now),
        conn_paths_sent(sc, d.h3s.conn, Some(dg)),
        dg.path == v,
        sc.paths.paths == c.h3s.conn.paths.paths,
        crate::chal_wait::asks_one(dg) ==> sc == c.h3s.conn && c.h3s.conn.v_phase_spec() is Open,
        sc == c.h3s.conn ==> d.h3s.conn.now == quic::api_spec::ld_run::clamped(now, c.h3s.conn.now),
        x matches Act::Sent { at, .. } && ev_now(h[at]) == now,
        m.contains_key(v),
    ensures
        forall|s: int| tr(c.h3s.conn.paths.paths, v).len() <= s < tr(d.h3s.conn.paths.paths, v).len()
            && (#[trigger] tr(d.h3s.conn.paths.paths, v)[s]) is Asked ==> waits_until(h, cfg, l, a, ev_now(h[x->Sent_at]), m[v])
            == tr(d.h3s.conn.paths.paths, v)[s]->Asked_now + 3 * tr(d.h3s.conn.paths.paths, v)[s]->Asked_pto_us,
{
    hide(waits_until);
    let (t, u) = (tr(c.h3s.conn.paths.paths, v), tr(d.h3s.conn.paths.paths, v));
    let fs = quic::api_spec::path_heard::path_frames(dg);
    let n = quic::datagram::out_datagram_len(dg);
    assert(u.len() == t.len() + fs.len() + 1 && u.last() == quic::amp::AmpEv::Sent(n) && forall|i: int| 0 <= i < fs.len()
        ==> frame_out(#[trigger] u[t.len() + i], fs[i], d.h3s.conn.now, n)) by {
        reveal(paths_sent);
    }
    assert forall|s: int| t.len() <= s < u.len() && (#[trigger] u[s]) is Asked implies waits_until(h, cfg, l, a, ev_now(h[x->Sent_at]), m[v])
        == u[s]->Asked_now + 3 * u[s]->Asked_pto_us by {
        let i = s - t.len();
        assert(i < fs.len());
        assert(frame_out(u[t.len() + i], fs[i], d.h3s.conn.now, n));
        assert(fs[i] is PathChallenge);
        assert(crate::chal_wait::asks_one(dg));
        assert(c.h3s.conn.now <= now && kept_on(q0, c, m, now)) by {
            reveal(told_at);
        }
        assert(d.h3s.conn.now == now);
        assert(u[s]->Asked_pto_us == conn_chal_pto(sc, v)) by {
            reveal(asked_pto);
        }
        crate::chal_unit::lemma_send_wait(h, cfg, l, b, a, q0, c, m, v, now);
    }
}

/// One datagram of the unit, of the path `p`.
#[verifier::spinoff_prover]
proof fn lemma_waits_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, x: Act, q0: SpecQuicServer, c: SpecQuicServer, now: u64,
    d: SpecQuicServer, v: PathId, bytes: Seq<u8>, m: Map<PathId, Addr>, p: PathId)
    requires
        starts(h, cfg, l, b, q0, m, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        went(h, b, a, now),
        told_at(h, cfg, l, a, q0, c, m, now),
        transmit_step(c, now, d, Some(v), bytes),
        bytes.len() <= quic::datagram::MAX_DATAGRAM,
        x matches Act::Sent { at, ps, .. } && ps == d.h3s.conn.v_out_log().last().packets && ev_peer(h[at]) == m[v] && ev_data(h[at]) == bytes
            && ev_now(h[at]) == now,
        m.contains_key(v),
        m.contains_key(p),
        addrs_apart(m),
        crate::amps::no_drop(a),
        c.h3s.conn.paths.paths.has(p),
        met_told(h, a, c.h3s.conn.paths.paths.path(p), m[p]),
        waits_placed(h, cfg, l, a, c.h3s.conn.paths.paths.path(p).amp_trace, m[p]),
    ensures
        waits_placed(h, cfg, l, a.push(x), d.h3s.conn.paths.paths.path(p).amp_trace, m[p]),
{
    hide(waits_until);
    crate::met_chain::lemma_met_one(h, a, x, c, now, d, v, bytes, m, p);
    let (sc, dg) = crate::chal_poll::lemma_send_open(c, now, d, v, bytes);
    let (pa, pb) = (c.h3s.conn.paths.paths, d.h3s.conn.paths.paths);
    assert(pa.wf() && pb.wf()) by {
        crate::met_chain::lemma_trs(c, now, d, v, bytes);
    }
    crate::met_chain::lemma_at(pa, p);
    crate::met_chain::lemma_at(pb, p);
    let (t, u) = (pa.path(p).amp_trace, pb.path(p).amp_trace);
    assert(t == tr(sc.paths.paths, p));
    assert(u == tr(pb, p));
    reveal(paths_sent);
    if p != v {
        assert(u == t);
        assert(t.is_prefix_of(u)) by {
            assert(u.take(t.len() as int) =~= t);
        }
        assert(a.is_prefix_of(a.push(x))) by {
            assert(a.push(x).take(a.len() as int) =~= a);
        }
        crate::met_waits::lemma_waits_grown(h, cfg, l, a, a.push(x), t, u, m[p]);
    } else {
        assert(quic::api_spec::path_heard::tr_grew(t, u));
        reveal(met_told);
        lemma_new_waits(h, cfg, l, b, a, x, q0, c, now, d, v, m, sc, dg);
        crate::met_waits::lemma_waits_added(h, cfg, l, a, x, t, u, m[p]);
    }
}

/// The acts and the history of each held path after `i` sends.
#[verifier::spinoff_prover]
pub proof fn lemma_waits_chain(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, s0: SpecSlot, now: u64, n0: int, chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>, xs: Seq<Act>, r: LdRun, o: int, i: int, p: PathId)
    requires
        b.len() > 0,
        crate::amps::no_drop(b),
        starts(h, cfg, l, b, s0.q, s0.addrs, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        all_sent(h, xs, now),
        chain.len() > xs.len(),
        chain[0] == s0.q,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v])->Sent_at == n0 + v && xs[v]->Sent_ps == chain[v + 1].h3s.conn.v_out_log().last().packets,
        forall|v: int| 0 <= v < xs.len() ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, v),
        0 <= i <= xs.len(),
        addrs_apart(s0.addrs),
        forall|q: PathId| #[trigger] s0.q.h3s.conn.paths.paths.has(q) <==> s0.addrs.contains_key(q),
        s0.q.h3s.conn.paths.paths.has(p),
        met_told(h, b, s0.q.h3s.conn.paths.paths.path(p), s0.addrs[p]),
        waits_placed(h, cfg, l, b, s0.q.h3s.conn.paths.paths.path(p).amp_trace, s0.addrs[p]),
    ensures
        waits_placed(h, cfg, l, weave(r, s0.addrs, true, o, b, xs, i), chain[i].h3s.conn.paths.paths.path(p).amp_trace, s0.addrs[p]),
    decreases i,
{
    hide(waits_until);
    let (q0, m) = (s0.q, s0.addrs);
    assert(m.contains_key(p));
    let t0 = q0.h3s.conn.paths.paths.path(p).amp_trace;
    assert(t0.is_prefix_of(t0)) by {
        assert(t0.take(t0.len() as int) =~= t0);
    }
    if i == 0 {
        crate::chal_unit::lemma_weave_start(r, m, o, b, xs);
        let w = weave(r, m, true, o, b, xs, 0);
        crate::met_waits::lemma_waits_grown(h, cfg, l, b, w, t0, t0, m[p]);
    } else {
        let v = i - 1;
        lemma_waits_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, v, p);
        crate::met_chain::lemma_met_chain(h, b, s0, now, n0, chain, paths, xs, r, o, v, p);
        crate::chal_unit::lemma_chal_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, v);
        crate::chal_unit::lemma_went_weave(h, r, m, o, b, xs, v, now);
        let a = weave(r, m, true, o, b, xs, v);
        let x = xs[v];
        assert(x is Sent && x->Sent_at == n0 + v && sendish(h, x, now));
        assert(sent_at(h, n0, s0, now, paths, chain, v));
        let u = paths[v];
        crate::met_chain::lemma_keys_step(chain[v], now, chain[i], u, h[n0 + v]->Sent_bytes);
        lemma_waits_one(h, cfg, l, b, a, x, q0, chain[v], now, chain[i], u, h[n0 + v]->Sent_bytes, m, p);
        crate::met_chain::lemma_met_one(h, a, x, chain[v], now, chain[i], u, h[n0 + v]->Sent_bytes, m, p);
        crate::chal_unit::lemma_weave_next(r, m, o, b, xs, v);
        let w = weave(r, m, true, o, b, xs, i);
        let tv = chain[i].h3s.conn.paths.paths.path(p).amp_trace;
        assert(tv.is_prefix_of(tv)) by {
            assert(tv.take(tv.len() as int) =~= tv);
        }
        crate::met_waits::lemma_waits_grown(h, cfg, l, a.push(x), w, tv, tv, m[p]);
    }
}

} // verus!
