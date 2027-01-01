//! `chal_still::live_told` over a whole `Transmit` unit (row mm-rec-paths, the failing timer's road step): send by send along
//! `sent_ok`'s chain, beside `chal_unit`. A datagram that carries a PATH_CHALLENGE is the live send of the path it goes on
//! (`chal_live::lemma_live_start`), waited as long as the statement waits by `chal_unit`'s equality of the two waits; any other
//! leaves each challenge timed as it was and asks its address nothing. Recovery's acts between the sends send and open nothing.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_live::{lemma_live_grown, lemma_live_start, live_at, meets, asks_any};
use crate::chal_poll::*;
use crate::chal_still::{clock, live_told, send_live};
use crate::chal_unit::*;
use crate::chal_wait::asks_one;
use crate::chal_went::*;
use crate::master::*;
use crate::slot_paths::addrs_apart;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use crate::ConnId;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_chal_pto, conn_paths_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frames, paths_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_sent::{lemma_sent_asked, lemma_sent_timed};
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add};
#[cfg(verus_keep_ghost)]
use quic::path::{expiry, timed, Paths};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;

verus! {

/// Acts that send and open nothing leave every live send live.
#[verifier::spinoff_prover]
pub proof fn lemma_told_rec(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, ps: Paths, m: Map<PathId, Addr>)
    requires
        live_told(h, cfg, l, a, ps, m),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Sent) && !(b[i] is Opened),
    ensures
        live_told(h, cfg, l, b, ps, m),
{
    reveal(live_told);
    assert forall|q: PathId| #[trigger] ps.has(q) && m.contains_key(q) && timed(ps.path(q)) implies send_live(h, cfg, l, b, ps, q, m[q]) by {
        assert(send_live(h, cfg, l, a, ps, q, m[q]));
        reveal(send_live);
        let d = (ps.path(q).challenge->0).0@;
        let (n, t) = choose|n: int, t: int| #[trigger] live_at(h, cfg, l, a, n, m[q], d, t) && expiry(ps.path(q)) == clock(t);
        assert forall|i: int| a.len() <= i < b.len() implies !#[trigger] meets(h, b, i, m[q], d, t) by {
            assert(!(b[i] is Sent) && !(b[i] is Opened));
        }
        lemma_live_grown(h, cfg, l, a, b, n, m[q], d, t);
        assert(live_at(h, cfg, l, b, n, m[q], d, t) && expiry(ps.path(q)) == clock(t));
    }
}

/// A datagram with a PATH frame is its one packet's frames.
proof fn lemma_one_packet(a: Paths, b: Paths, d: SpecOutDatagram, now: u64, j: int, e: Seq<u8>) -> (i: int)
    requires
        paths_sent(a, b, Some(d), now),
        0 <= j < d.packets.len(),
        d.packets[j].frames.contains(SpecFrame::PathChallenge(e)),
    ensures
        j == 0,
        0 <= i < path_frames(d).len(),
        path_frames(d)[i] == SpecFrame::PathChallenge(e),
        asks_one(d),
{
    reveal(paths_sent);
    let k = choose|k: int| 0 <= k < d.packets[j].frames.len() && d.packets[j].frames[k] == SpecFrame::PathChallenge(e);
    assert(quic::api_spec::path_heard::path_frame(d.packets[j].frames[k]));
    assert(path_frames(d).len() > 0);
    assert(path_frames(d) == d.packets[0].frames);
    assert(d.packets[0].frames[k] is PathChallenge);
    k
}

/// One send, of the path it goes on: it is the live send of what it times.
#[verifier::spinoff_prover]
proof fn lemma_send_asked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, s: SpecConn, n: SpecConn, dg: SpecOutDatagram,
    to: Addr, i: int)
    requires
        conn_paths_sent(s, n, Some(dg)),
        x matches Act::Sent { at, ps, .. } && ps == dg.packets && ev_peer(h[at]) == to && ev_now(h[at]) == n.now,
        n.paths.paths.wf(),
        n.paths.paths.has(dg.path),
        0 <= i < path_frames(dg).len(),
        path_frames(dg)[i] is PathChallenge,
        dg.packets.len() > 0,
        dg.packets[0].frames == path_frames(dg),
        waits_until(h, cfg, l, a, n.now, to) == n.now + 3 * conn_chal_pto(s, dg.path),
    ensures
        send_live(h, cfg, l, a.push(x), n.paths.paths, dg.path, to),
{
    hide(waits_until);
    let (ps, ps2) = (s.paths.paths, n.paths.paths);
    let q = dg.path;
    let pto = conn_chal_pto(s, q);
    lemma_sent_asked(ps, ps2, dg, n.now, pto, i);
    let e = path_frames(dg)[i]->PathChallenge_0;
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert(b[a.len() as int] == x);
    assert(dg.packets[0].frames[i] == SpecFrame::PathChallenge(e));
    assert(dg.packets[0].frames.contains(SpecFrame::PathChallenge(e)));
    assert(asks_at(h, b, b.len() - 1, e, to));
    lemma_live_start(h, cfg, l, b, to, e);
    let t = waits_until(h, cfg, l, a, n.now, to);
    assert(live_at(h, cfg, l, b, a.len() as int, to, (ps2.path(q).challenge->0).0@, t));
    assert(expiry(ps2.path(q)) == clock(t));
    reveal(send_live);
}

/// One send keeps it.
#[verifier::spinoff_prover]
pub proof fn lemma_told_send(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, s: SpecConn, n: SpecConn, dg: SpecOutDatagram,
    m: Map<PathId, Addr>)
    requires
        live_told(h, cfg, l, a, s.paths.paths, m),
        conn_paths_sent(s, n, Some(dg)),
        x matches Act::Sent { at, ps, .. } && ps == dg.packets && ev_peer(h[at]) == m[dg.path] && ev_now(h[at]) == n.now,
        m.contains_key(dg.path),
        addrs_apart(m),
        s.paths.paths.wf(),
        n.paths.paths.wf(),
        forall|q: PathId| #[trigger] n.paths.paths.has(q) == s.paths.paths.has(q),
        asks_one(dg) ==> waits_until(h, cfg, l, a, n.now, m[dg.path]) == n.now + 3 * conn_chal_pto(s, dg.path),
    ensures
        live_told(h, cfg, l, a.push(x), n.paths.paths, m),
{
    hide(waits_until);
    reveal(live_told);
    let (ps, ps2) = (s.paths.paths, n.paths.paths);
    let b = a.push(x);
    assert forall|q: PathId| #[trigger] ps2.has(q) && m.contains_key(q) && timed(ps2.path(q)) implies send_live(h, cfg, l, b, ps2, q, m[q]) by {
        if q == dg.path && exists|i: int| 0 <= i < path_frames(dg).len() && (#[trigger] path_frames(dg)[i]) is PathChallenge {
            let i = choose|i: int| 0 <= i < path_frames(dg).len() && (#[trigger] path_frames(dg)[i]) is PathChallenge;
            assert(dg.packets.len() > 0 && dg.packets[0].frames == path_frames(dg));
            assert(dg.packets[0].frames[i] is PathChallenge);
            assert(asks_one(dg));
            lemma_send_asked(h, cfg, l, a, x, s, n, dg, m[q], i);
        } else {
            // It asks `m[q]` nothing.
            assert forall|e: Seq<u8>| !#[trigger] asks_at(h, b, a.len() as int, e, m[q]) by {
                if asks_at(h, b, a.len() as int, e, m[q]) {
                    assert(b[a.len() as int] == x);
                    assert(m[dg.path] == m[q]);
                    assert(dg.path == q);
                    let j = choose|j: int| 0 <= j < dg.packets.len() && (#[trigger] dg.packets[j]).frames.contains(SpecFrame::PathChallenge(e));
                    let i = lemma_one_packet(ps, ps2, dg, n.now, j, e);
                    assert(path_frames(dg)[i] is PathChallenge);
                }
            }
            assert(ps.has(q));
            lemma_sent_timed(ps, ps2, Some(dg), n.now, q);
            assert(timed(ps.path(q)) && ps2.path(q).challenge == ps.path(q).challenge);
            assert(send_live(h, cfg, l, a, ps, q, m[q]));
            reveal(send_live);
            let d = (ps.path(q).challenge->0).0@;
            let (k, t) = choose|k: int, t: int| #[trigger] live_at(h, cfg, l, a, k, m[q], d, t) && expiry(ps.path(q)) == clock(t);
            assert(a.is_prefix_of(b)) by {
                assert(b.take(a.len() as int) =~= a);
            }
            assert forall|i: int| a.len() <= i < b.len() implies !#[trigger] meets(h, b, i, m[q], d, t) by {
                assert(b[i] == x);
                assert(!asks_any(h, b, i, m[q]));
            }
            lemma_live_grown(h, cfg, l, a, b, k, m[q], d, t);
            assert(live_at(h, cfg, l, b, k, m[q], (ps2.path(q).challenge->0).0@, t) && expiry(ps2.path(q)) == clock(t));
        }
    }
}

/// Recovery's steps put after acts send and open nothing, so they keep it.
#[verifier::spinoff_prover]
proof fn lemma_told_steps(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m2: Map<PathId, Addr>, i: int, j: int, ps: Paths,
    m: Map<PathId, Addr>)
    requires
        live_told(h, cfg, l, a, ps, m),
        a.len() > 0,
    ensures
        live_told(h, cfg, l, join(a, run_acts(r, m2, i, j)), ps, m),
{
    let ys = run_acts(r, m2, i, j);
    let b = a + ys;
    // A send that one of them were would have been at both times.
    lemma_run_sendish(h, r, m2, i, j, 0);
    lemma_run_sendish(h, r, m2, i, j, 1);
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Sent) && !(b[k] is Opened) by {
        assert(b[k] == ys[k - a.len()]);
        assert(sendish(h, ys[k - a.len()], 0) && sendish(h, ys[k - a.len()], 1));
    }
    lemma_told_rec(h, cfg, l, a, b, ps, m);
}

/// The chain after `i` sends.
#[verifier::spinoff_prover]
proof fn lemma_told_chain(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, s0: SpecSlot, now: u64, n0: int,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>, r: LdRun, o: int, i: int)
    requires
        starts(h, cfg, l, b, s0.q, s0.addrs, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        all_sent(h, xs, now),
        chain.len() > xs.len(),
        chain[0] == s0.q,
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v])->Sent_at == n0 + v && xs[v]->Sent_ps == chain[v + 1].h3s.conn.v_out_log().last().packets,
        forall|v: int| 0 <= v < xs.len() ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, v),
        0 <= i <= xs.len(),
        live_told(h, cfg, l, b, s0.q.h3s.conn.paths.paths, s0.addrs),
        trs_lawful(s0.q.h3s.conn),
        addrs_apart(s0.addrs),
        forall|q: PathId| #[trigger] s0.q.h3s.conn.paths.paths.has(q) <==> s0.addrs.contains_key(q),
    ensures
        live_told(h, cfg, l, weave(r, s0.addrs, true, o, b, xs, i), chain[i].h3s.conn.paths.paths, s0.addrs),
        forall|q: PathId| #[trigger] chain[i].h3s.conn.paths.paths.has(q) <==> s0.addrs.contains_key(q),
        trs_lawful(chain[i].h3s.conn),
    decreases i,
{
    hide(waits_until);
    let (q0, m) = (s0.q, s0.addrs);
    assert(b.len() > 0) by {
        reveal(settled_on);
    }
    lemma_went_weave(h, r, m, o, b, xs, i, now);
    if i == 0 {
        assert(weave(r, m, true, o, b, xs, 0) == join(b, run_acts(r, m, o, stop(r, true, o, xs, 0))));
        lemma_told_steps(h, cfg, l, b, r, m, o, stop(r, true, o, xs, 0), q0.h3s.conn.paths.paths, m);
    } else {
        let v = i - 1;
        lemma_told_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, v);
        lemma_went_weave(h, r, m, o, b, xs, v, now);
        lemma_chal_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, v);
        assert(sent_at(h, n0, s0, now, paths, chain, v));
        let a = weave(r, m, true, o, b, xs, v);
        let x = xs[v];
        assert(x is Sent && x->Sent_at == n0 + v && sendish(h, x, now));
        assert(a.len() > 0) by {
            reveal(went);
        }
        lemma_told_one(h, cfg, l, b, a, x, q0, chain[v], now, chain[i], paths[v], h[n0 + v]->Sent_bytes, m);
        assert(!is_rec(x) && moved(a, x) == x);
        lemma_told_steps(h, cfg, l, a.push(x), r, m, stop(r, true, o, xs, v), stop(r, true, o, xs, i), chain[i].h3s.conn.paths.paths, m);
        assert(weave(r, m, true, o, b, xs, i) == join(put(a, x), run_acts(r, m, stop(r, true, o, xs, v), stop(r, true, o, xs, i))));
    }
}

/// One datagram of the unit.
#[verifier::spinoff_prover]
proof fn lemma_told_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, x: Act, q0: SpecQuicServer, c: SpecQuicServer,
    now: u64, d: SpecQuicServer, p: PathId, bytes: Seq<u8>, m: Map<PathId, Addr>)
    requires
        starts(h, cfg, l, b, q0, m, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        went(h, b, a, now),
        told_at(h, cfg, l, a, q0, c, m, now),
        transmit_step(c, now, d, Some(p), bytes),
        x matches Act::Sent { at, ps, .. } && ps == d.h3s.conn.v_out_log().last().packets && ev_peer(h[at]) == m[p] && ev_now(h[at]) == now,
        m.contains_key(p),
        addrs_apart(m),
        live_told(h, cfg, l, a, c.h3s.conn.paths.paths, m),
        forall|q: PathId| #[trigger] c.h3s.conn.paths.paths.has(q) <==> m.contains_key(q),
    ensures
        live_told(h, cfg, l, a.push(x), d.h3s.conn.paths.paths, m),
        forall|q: PathId| #[trigger] d.h3s.conn.paths.paths.has(q) <==> m.contains_key(q),
        trs_lawful(d.h3s.conn),
{
    hide(waits_until);
    let (s, dg) = lemma_send_open(c, now, d, p, bytes);
    assert(trs_lawful(c.h3s.conn) && trs_lawful(d.h3s.conn)) by {
        reveal(transmit_step);
        reveal(quictls::api_spec::qs_step::both_kept);
    }
    assert(c.h3s.conn.paths.paths.wf() && d.h3s.conn.paths.paths.wf()) by {
        reveal(trs_lawful);
    }
    if asks_one(dg) {
        reveal(told_at);
        lemma_starts_conn(h, cfg, l, b, q0, m, now);
        lemma_send_wait(h, cfg, l, b, a, q0, c, m, p, now);
        assert(d.h3s.conn.now == now);
    } else {
        // The act's time is the server's: a send that asks nothing may be of a closing connection.
        reveal(paths_sent);
    }
    if d.h3s.conn.now == now {
        lemma_told_send(h, cfg, l, a, x, s, d.h3s.conn, dg, m);
    } else {
        lemma_told_plain(h, cfg, l, a, x, s, d.h3s.conn, dg, m);
    }
}

/// A send that asks nothing keeps it, at whatever time.
#[verifier::spinoff_prover]
proof fn lemma_told_plain(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, s: SpecConn, n: SpecConn, dg: SpecOutDatagram,
    m: Map<PathId, Addr>)
    requires
        live_told(h, cfg, l, a, s.paths.paths, m),
        conn_paths_sent(s, n, Some(dg)),
        x matches Act::Sent { at, ps, .. } && ps == dg.packets && ev_peer(h[at]) == m[dg.path],
        m.contains_key(dg.path),
        addrs_apart(m),
        s.paths.paths.wf(),
        n.paths.paths.wf(),
        forall|q: PathId| #[trigger] n.paths.paths.has(q) == s.paths.paths.has(q),
        !asks_one(dg),
    ensures
        live_told(h, cfg, l, a.push(x), n.paths.paths, m),
{
    reveal(live_told);
    let (ps, ps2) = (s.paths.paths, n.paths.paths);
    let b = a.push(x);
    assert(!exists|i: int| 0 <= i < path_frames(dg).len() && (#[trigger] path_frames(dg)[i]) is PathChallenge) by {
        if exists|i: int| 0 <= i < path_frames(dg).len() && (#[trigger] path_frames(dg)[i]) is PathChallenge {
            let i = choose|i: int| 0 <= i < path_frames(dg).len() && (#[trigger] path_frames(dg)[i]) is PathChallenge;
            assert(dg.packets[0].frames[i] is PathChallenge);
        }
    }
    assert forall|q: PathId| #[trigger] ps2.has(q) && m.contains_key(q) && timed(ps2.path(q)) implies send_live(h, cfg, l, b, ps2, q, m[q]) by {
        assert forall|e: Seq<u8>| !#[trigger] asks_at(h, b, a.len() as int, e, m[q]) by {
            if asks_at(h, b, a.len() as int, e, m[q]) {
                assert(b[a.len() as int] == x);
                assert(m[dg.path] == m[q]);
                assert(dg.path == q);
                let j = choose|j: int| 0 <= j < dg.packets.len() && (#[trigger] dg.packets[j]).frames.contains(SpecFrame::PathChallenge(e));
                let i = lemma_one_packet(ps, ps2, dg, n.now, j, e);
            }
        }
        assert(ps.has(q));
        lemma_sent_timed(ps, ps2, Some(dg), n.now, q);
        assert(timed(ps.path(q)) && ps2.path(q).challenge == ps.path(q).challenge);
        assert(send_live(h, cfg, l, a, ps, q, m[q]));
        reveal(send_live);
        let d = (ps.path(q).challenge->0).0@;
        let (k, t) = choose|k: int, t: int| #[trigger] live_at(h, cfg, l, a, k, m[q], d, t) && expiry(ps.path(q)) == clock(t);
        assert(a.is_prefix_of(b)) by {
            assert(b.take(a.len() as int) =~= a);
        }
        assert forall|i: int| a.len() <= i < b.len() implies !#[trigger] meets(h, b, i, m[q], d, t) by {
            assert(b[i] == x);
            assert(!asks_any(h, b, i, m[q]));
        }
        lemma_live_grown(h, cfg, l, a, b, k, m[q], d, t);
        assert(live_at(h, cfg, l, b, k, m[q], (ps2.path(q).challenge->0).0@, t) && expiry(ps2.path(q)) == clock(t));
    }
}

/// The road step of `live_told`, of a transmit, from the view it starts from (`chal_unit::starts`), on the path the acts are on
/// and not failed (`settled_on`).
#[verifier::spinoff_prover]
pub proof fn lemma_told_transmit(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecServer, c: ConnId, now: u64, new: SpecServer,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>, r: LdRun, o: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.is_prefix_of(h),
        old.hist.len() <= new.hist.len(),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        xs.len() == new.hist.len() - old.hist.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
            == chain[v + 1].h3s.conn.v_out_log().last().packets,
        starts(h, cfg, l, b, old.slots[c].q, old.slots[c].addrs, now),
        live_told(h, cfg, l, b, old.slots[c].q.h3s.conn.paths.paths, old.slots[c].addrs),
        trs_lawful(old.slots[c].q.h3s.conn),
        addrs_apart(old.slots[c].addrs),
        forall|q: PathId| #[trigger] old.slots[c].q.h3s.conn.paths.paths.has(q) <==> old.slots[c].addrs.contains_key(q),
    ensures
        live_told(h, cfg, l, woven(r, new.slots[c].addrs, true, o, b, xs), new.slots[c].q.h3s.conn.paths.paths, new.slots[c].addrs),
{
    hide(waits_until);
    let s0 = old.slots[c];
    let m = s0.addrs;
    let n0 = old.hist.len() as int;
    let k = new.hist.len() - old.hist.len();
    assert(new.slots[c].addrs == m);
    assert(chain[0] == s0.q);
    lemma_unit_sent(h, old, c, now, new, chain, paths, xs);
    lemma_told_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, k);
    assert(b.len() > 0) by {
        reveal(settled_on);
    }
    lemma_went_weave(h, r, m, o, b, xs, k, now);
    let a = weave(r, m, true, o, b, xs, k);
    assert(a.len() > 0) by {
        reveal(went);
    }
    let q = new.slots[c].q;
    assert(chain.last() == q);
    let s = stop(r, true, o, xs, k);
    lemma_told_steps(h, cfg, l, a, r, m, s, r.steps.len() as int, chain[k].h3s.conn.paths.paths, m);
    let w = woven(r, m, true, o, b, xs);
    assert(w == join(a, run_acts(r, m, s, r.steps.len() as int)));
    lemma_told_tail(h, cfg, l, w, chain[k], now, q, m);
}

/// The poll that found nothing more to send keeps it.
#[verifier::spinoff_prover]
proof fn lemma_told_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: SpecQuicServer, now: u64, q: SpecQuicServer, m: Map<PathId, Addr>)
    requires
        live_told(h, cfg, l, a, c.h3s.conn.paths.paths, m),
        forall|p: PathId| #[trigger] c.h3s.conn.paths.paths.has(p) <==> m.contains_key(p),
        trs_lawful(c.h3s.conn),
        q == c || transmit_step(c, now, q, None, Seq::empty()),
    ensures
        live_told(h, cfg, l, a, q.h3s.conn.paths.paths, m),
{
    if q != c {
        let (ps, ps2) = (c.h3s.conn.paths.paths, q.h3s.conn.paths.paths);
        assert(trs_lawful(q.h3s.conn)) by {
            reveal(transmit_step);
            reveal(quictls::api_spec::qs_step::both_kept);
        }
        assert(c.h3s.conn.rs is Some && c.h3s.conn.paths.paths.wf() && q.h3s.conn.paths.paths.wf()) by {
            reveal(trs_lawful);
        }
        crate::amps::lemma_no_poll(c, now, q);
        crate::chal_still::lemma_told_quiet(h, cfg, l, a, a, c.h3s.conn, q.h3s.conn, None, 0, m, m);
    }
}

} // verus!
