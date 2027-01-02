//! `chal_wait::chal_told` over a whole `Transmit` unit (row mm-rec-paths, a path's failure): send by send along `sent_ok`'s chain.
//! Each challenge of the unit is timed by the PTO the connection had before it (a send takes no round-trip sample), and waited
//! by the statement as long as before it (`chal_went`), so at the view the unit starts from, on the path the acts are on, the
//! two waits are one.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_wait::{asks_one, chal_told, lemma_chal_kept, lemma_chal_send, lemma_chal_wait};
use crate::chal_went::*;
use crate::gone_paths::rtt_as;
use crate::master::*;
use crate::theorem::*;
use crate::woven::*;
use crate::chal_poll::*;
use crate::ConnId;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_chal_pto, conn_paths_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{lemma_rtt_like, rtt_like};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{paths_sent, tr, tr_same};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{qs_aead_close, qs_close_due, qs_tx_kp, qs_updated};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;

verus! {

/// The unit's starting view: the connection `q0` of the slot, its table `m`, the acts `b`.
#[verifier::opaque]
pub open spec fn starts(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, q0: SpecQuicServer, m: Map<PathId, Addr>, now: u64) -> bool {
    &&& quic::conn::conn_ld_ok(q0.h3s.conn)
    &&& q0.h3s.conn.v_phase_spec() is Open ==> q0.h3s.conn.now <= now
    &&& rtt_as(h, cfg, l, b, q0.h3s.conn.ld.now_state(), m)
    &&& m.contains_key(q0.h3s.conn.paths.paths.active_spec())
    &&& m[q0.h3s.conn.paths.paths.active_spec()] == current_path(h, cfg, l, b)
    &&& q0.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, b).1)
    &&& chal_told(h, cfg, l, b, q0.h3s.conn.paths.paths, m)
}

/// What the chain state `q` has after acts `a`.
#[verifier::opaque]
pub open spec fn told_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q0: SpecQuicServer, q: SpecQuicServer, m: Map<PathId, Addr>, now: u64) -> bool {
    &&& chal_told(h, cfg, l, a, q.h3s.conn.paths.paths, m)
    &&& q.h3s.conn.v_phase_spec() is Open ==> q0.h3s.conn.v_phase_spec() is Open && kept_on(q0, q, m, now)
}

/// The unit's datagrams are records sent at `now`.
pub open spec fn all_sent(h: Seq<Ev>, xs: Seq<Act>, now: u64) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now)
}

/// What the view a unit starts from says of the connection alone.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_starts_conn(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, q0: SpecQuicServer, m: Map<PathId, Addr>, now: u64)
    requires
        starts(h, cfg, l, b, q0, m, now),
    ensures
        quic::conn::conn_ld_ok(q0.h3s.conn),
        q0.h3s.conn.v_phase_spec() is Open ==> q0.h3s.conn.now <= now,
        forall|x: PathId| #[trigger] m.contains_key(x) ==> q0.h3s.conn.ld.now_state().v.cc.contains_key(path_slot(x))
            && q0.h3s.conn.ld.now_state().v.rtt.contains_key(path_slot(x)),
{
    reveal(starts);
    assert forall|x: PathId| #[trigger] m.contains_key(x) implies q0.h3s.conn.ld.now_state().v.cc.contains_key(path_slot(x))
        && q0.h3s.conn.ld.now_state().v.rtt.contains_key(path_slot(x)) by {
        reveal(rtt_as);
    }
}

/// The two waits of a challenge asked at chain state `q`, after acts `a`, are one: they are so at the view the unit starts from.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_send_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, q0: SpecQuicServer, q: SpecQuicServer, m: Map<PathId, Addr>, p: PathId, now: u64)
    requires
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        went(h, b, a, now),
        starts(h, cfg, l, b, q0, m, now),
        m.contains_key(p),
        kept_on(q0, q, m, now),
    ensures
        waits_until(h, cfg, l, a, now, m[p]) == now + 3 * conn_chal_pto(q.h3s.conn, p),
{
    reveal(starts);
    let x = current_path(h, cfg, l, b);
    lemma_went_settled(h, cfg, l, b, a, now, x);
    lemma_alike_waits(h, cfg, l, b, a, now, x, now, m[p]);
    lemma_chal_wait(h, cfg, l, b, q0.h3s.conn, m, p, now);
    let (c0, c) = (q0.h3s.conn, q.h3s.conn);
    let active = c0.paths.paths.active_spec();
    assert(c0.rs->0 == c0.ld.now_state().v && c.rs->0 == c.ld.now_state().v) by {
        reveal(quic::conn::conn_ld_ok);
    }
    assert(rtt_like(c0.ld.now_state().v, c.ld.now_state().v, path_slot(active)));
    assert(rtt_like(c0.ld.now_state().v, c.ld.now_state().v, path_slot(p)));
}

/// The acts of the unit up to its `i`th datagram are such as do not move the wait.
pub(crate) proof fn lemma_went_weave(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, i: int, now: u64)
    requires
        b.len() > 0,
        0 <= i <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now),
    ensures
        went(h, b, weave(r, m, true, o, b, xs, i), now),
    decreases i,
{
    lemma_went_same(h, b, now);
    if i <= 0 {
        let ys = run_acts(r, m, o, stop(r, true, o, xs, 0));
        lemma_run_sendish(h, r, m, o, stop(r, true, o, xs, 0), now);
        lemma_went_add(h, b, b, ys, now);
    } else {
        lemma_went_weave(h, r, m, o, b, xs, i - 1, now);
        let a = weave(r, m, true, o, b, xs, i - 1);
        let e = xs[i - 1];
        assert(e is Sent);
        assert(!crate::strip::is_rec(e) && moved(a, e) == e);
        lemma_went_push(h, b, a, e, now);
        let (s, t) = (stop(r, true, o, xs, i - 1), stop(r, true, o, xs, i));
        lemma_run_sendish(h, r, m, s, t, now);
        lemma_went_add(h, b, put(a, e), run_acts(r, m, s, t), now);
    }
}

/// The acts of the unit up to its `i + 1`st datagram begin with those up to the `i`th and that datagram.
pub(crate) proof fn lemma_weave_next(r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, i: int)
    requires
        0 <= i < xs.len(),
        xs[i] is Sent,
        weave(r, m, true, o, b, xs, i).len() > 0,
    ensures
        weave(r, m, true, o, b, xs, i).push(xs[i]).is_prefix_of(weave(r, m, true, o, b, xs, i + 1)),
{
    let a = weave(r, m, true, o, b, xs, i);
    let e = xs[i];
    assert(!crate::strip::is_rec(e) && moved(a, e) == e);
    let c = a.push(e);
    let d = weave(r, m, true, o, b, xs, i + 1);
    assert(d == c + run_acts(r, m, stop(r, true, o, xs, i), stop(r, true, o, xs, i + 1)));
    assert(d.take(c.len() as int) =~= c);
}

#[verifier::spinoff_prover]
proof fn lemma_chal_start(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, q0: SpecQuicServer, m: Map<PathId, Addr>, now: u64, a: Seq<Act>)
    requires
        starts(h, cfg, l, b, q0, m, now),
        b.is_prefix_of(a),
    ensures
        told_at(h, cfg, l, a, q0, q0, m, now),
{
    lemma_starts_conn(h, cfg, l, b, q0, m, now);
    assert(chal_told(h, cfg, l, b, q0.h3s.conn.paths.paths, m)) by {
        reveal(starts);
    }
    reveal(told_at);
    lemma_chal_kept(h, cfg, l, b, a, q0.h3s.conn.paths.paths, q0.h3s.conn.paths.paths, m, m);
    if q0.h3s.conn.v_phase_spec() is Open {
        assert forall|x: PathId| #[trigger] m.contains_key(x) implies rtt_like(q0.h3s.conn.ld.now_state().v, q0.h3s.conn.ld.now_state().v, path_slot(x)) by {}
    }
}

/// One datagram of the unit.
#[verifier::spinoff_prover]
proof fn lemma_chal_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, w: Seq<Act>, x: Act, q0: SpecQuicServer, c: SpecQuicServer,
    now: u64, d: SpecQuicServer, p: PathId, bytes: Seq<u8>, m: Map<PathId, Addr>)
    requires
        starts(h, cfg, l, b, q0, m, now),
        settled_on(h, cfg, l, b, now, current_path(h, cfg, l, b)),
        went(h, b, a, now),
        told_at(h, cfg, l, a, q0, c, m, now),
        transmit_step(c, now, d, Some(p), bytes),
        x matches Act::Sent { at, ps, .. } && ps == d.h3s.conn.v_out_log().last().packets && ev_peer(h[at]) == m[p] && ev_now(h[at]) == now
            && ev_data(h[at]) == bytes,
        m.contains_key(p),
        a.push(x).is_prefix_of(w),
    ensures
        told_at(h, cfg, l, w, q0, d, m, now),
{
    reveal(told_at);
    lemma_starts_conn(h, cfg, l, b, q0, m, now);
    let (s, dg) = lemma_send_open(c, now, d, p, bytes);
    crate::sent_known::lemma_step_len(c, now, d, p, bytes);
    if asks_one(dg) {
        lemma_send_wait(h, cfg, l, b, a, q0, c, m, p, now);
        assert(d.h3s.conn.now == now);
    }
    lemma_chal_send(h, cfg, l, a, x, s, d.h3s.conn, dg, m);
    lemma_chal_kept(h, cfg, l, a.push(x), w, d.h3s.conn.paths.paths, d.h3s.conn.paths.paths, m, m);
    if d.h3s.conn.v_phase_spec() is Open {
        lemma_kept_on_send(q0, c, now, d, p, bytes, m);
    }
    assert(told_at(h, cfg, l, w, q0, d, m, now));
}

/// The chain after `i` sends.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_chal_chain(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, s0: SpecSlot, now: u64, n0: int,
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
    ensures
        told_at(h, cfg, l, weave(r, s0.addrs, true, o, b, xs, i), s0.q, chain[i], s0.addrs, now),
    decreases i,
{
    let (q0, m) = (s0.q, s0.addrs);
    assert(b.len() > 0) by {
        reveal(settled_on);
    }
    lemma_went_weave(h, r, m, o, b, xs, i, now);
    if i == 0 {
        lemma_weave_start(r, m, o, b, xs);
        lemma_chal_start(h, cfg, l, b, q0, m, now, weave(r, m, true, o, b, xs, 0));
    } else {
        let v = i - 1;
        lemma_chal_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, v);
        lemma_went_weave(h, r, m, o, b, xs, v, now);
        assert(sent_at(h, n0, s0, now, paths, chain, v));
        let a = weave(r, m, true, o, b, xs, v);
        let x = xs[v];
        assert(x is Sent && x->Sent_at == n0 + v);
        assert(a.len() > 0) by {
            reveal(went);
        }
        lemma_weave_next(r, m, o, b, xs, v);
        lemma_chal_one(h, cfg, l, b, a, weave(r, m, true, o, b, xs, i), x, q0, chain[v], now, chain[i], paths[v], h[n0 + v]->Sent_bytes, m);
    }
    assert(told_at(h, cfg, l, weave(r, s0.addrs, true, o, b, xs, i), s0.q, chain[i], s0.addrs, now));
}

pub(crate) proof fn lemma_weave_start(r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        b.len() > 0,
    ensures
        b.is_prefix_of(weave(r, m, true, o, b, xs, 0)),
{
    let a = weave(r, m, true, o, b, xs, 0);
    assert(a == b + run_acts(r, m, o, stop(r, true, o, xs, 0)));
    assert(a.take(b.len() as int) =~= b);
}

/// The call that found nothing more to send, and the acts of the steps after the last datagram.
#[verifier::spinoff_prover]
proof fn lemma_chal_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, w: Seq<Act>, c: SpecQuicServer, now: u64, q: SpecQuicServer, m: Map<PathId, Addr>)
    requires
        chal_told(h, cfg, l, a, c.h3s.conn.paths.paths, m),
        a.is_prefix_of(w),
        q == c || transmit_step(c, now, q, None, Seq::empty()),
    ensures
        chal_told(h, cfg, l, w, q.h3s.conn.paths.paths, m),
{
    let (ps, ps2) = (c.h3s.conn.paths.paths, q.h3s.conn.paths.paths);
    if q == c {
        quic::api_spec::path_heard::lemma_tr_refl(ps);
    } else {
        lemma_send_none(c, now, q);
    }
    assert forall|x: PathId, s: int| ps2.ever(x) && 0 <= s < tr(ps2, x).len() && (#[trigger] tr(ps2, x)[s]) is Asked implies ps.ever(x) && s < tr(ps, x).len()
        && tr(ps, x)[s] == tr(ps2, x)[s] by {
        reveal(tr_same);
        assert(tr(ps2, x) == tr(ps, x));
    }
    lemma_chal_kept(h, cfg, l, a, w, ps, ps2, m, m);
}

/// The road step of `chal_told`, of a transmit: at the view it starts from, on the path the acts are on and not failed, the
/// unit keeps each challenge of the connection waited as long as the statement waits for it.
#[verifier::spinoff_prover]
pub proof fn lemma_chal_transmit(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecServer, c: ConnId, now: u64, new: SpecServer,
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
    ensures
        chal_told(h, cfg, l, woven(r, new.slots[c].addrs, true, o, b, xs), new.slots[c].q.h3s.conn.paths.paths, new.slots[c].addrs),
        // nor do they open a packet
        went(h, b, woven(r, new.slots[c].addrs, true, o, b, xs), now),
{
    let s0 = old.slots[c];
    let m = s0.addrs;
    let n0 = old.hist.len() as int;
    let k = new.hist.len() - old.hist.len();
    assert(new.slots[c].addrs == m);
    assert(chain[0] == s0.q);
    lemma_unit_sent(h, old, c, now, new, chain, paths, xs);
    lemma_chal_chain(h, cfg, l, b, s0, now, n0, chain, paths, xs, r, o, k);
    assert(b.len() > 0) by {
        reveal(settled_on);
    }
    lemma_went_weave(h, r, m, o, b, xs, k, now);
    let a = weave(r, m, true, o, b, xs, k);
    let w = woven(r, m, true, o, b, xs);
    assert(a.len() > 0) by {
        reveal(went);
    }
    assert(a.is_prefix_of(w)) by {
        assert(w == a + run_acts(r, m, stop(r, true, o, xs, k), r.steps.len() as int));
        assert(w.take(a.len() as int) =~= a);
    }
    let s = stop(r, true, o, xs, k);
    crate::chal_went::lemma_run_sendish(h, r, m, s, r.steps.len() as int, now);
    crate::chal_went::lemma_went_add(h, b, a, run_acts(r, m, s, r.steps.len() as int), now);
    let q = new.slots[c].q;
    assert(chain.last() == q);
    assert(chal_told(h, cfg, l, a, chain[k].h3s.conn.paths.paths, m)) by {
        reveal(told_at);
    }
    lemma_chal_tail(h, cfg, l, a, w, chain[k], now, q, m);
    assert(chal_told(h, cfg, l, woven(r, new.slots[c].addrs, true, o, b, xs), new.slots[c].q.h3s.conn.paths.paths, new.slots[c].addrs));
}

/// The sends of a unit, against the whole history.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_sent(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.is_prefix_of(h),
        xs.len() == new.hist.len() - old.hist.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v,
    ensures
        all_sent(h, xs, now),
        forall|v: int| 0 <= v < xs.len() ==> #[trigger] sent_at(h, old.hist.len() as int, old.slots[c], now, paths, chain, v),
{
    let n = old.hist.len() as int;
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now) by {
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, v));
        assert(new.hist[n + v] == h[n + v]);
    }
    assert forall|v: int| 0 <= v < xs.len() implies #[trigger] sent_at(h, n, old.slots[c], now, paths, chain, v) by {
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, v));
        assert(new.hist[n + v] == h[n + v]);
    }
}

} // verus!
