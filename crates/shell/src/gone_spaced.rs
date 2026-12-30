//! `closed_led` with ACK frames in several packets of the closing datagram, no two of them of one packet number space (RFC 9000 §12.3), as
//! an Initial, a Handshake and a 1-RTT packet that all acknowledge. Packet by packet, the estimate that loss recovery had before it is the
//! one that the acts without recovery's give (`lemma_spaced_rtt`): those judge its ACK frames as recovery did, for no earlier packet of the
//! datagram acknowledged anything of its space (`lemma_space_since`; RFC 9002 A.7).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::decided::all_judged;
use crate::exact::*;
use crate::fated::tp_is;
use crate::gone_first::lemma_slot_log;
use crate::gone_kept::*;
use crate::gone_alike::*;
use crate::gone_lead::*;
use crate::gone_took::lemma_idle_rtt;
use crate::heard_step::act_of;
use crate::home::*;
use crate::home_ack::*;
use crate::home_rtt::*;
use crate::heard::kept;
use crate::home_run::{home_slot, lemma_acts_at};
use quic::api_spec::ld_path::no_answer;
use crate::slept::counts_seen;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::sp;
use quic::api_spec::ld_after::{lemma_frames_grew, lemma_idle_grew};
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_gone::given_up;
use quic::api_spec::ld_path::homed;
use quic::api_spec::ld_run::{ld_ok, LdRun};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quictls::api_spec::qs_acts::acts_ok;
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_ran::{ack_tp_in, entry_ran, log_ran};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{ran_ok, tls_fold};
use quictls::api_spec::qs_view::SpecRand;
use quictls::glue::TlsCall;

verus! {

/// Of the packets `n` to `s` of `a`, no two with ACK frames are of one packet number space.
pub open spec fn acks_apart(a: Seq<Act>, n: int, s: int) -> bool {
    forall|i: int, j: int|
        n <= i < j <= s && !is_rec(#[trigger] a[i]) && !is_rec(#[trigger] a[j]) && !ackless_act(a[i]) && !ackless_act(a[j]) ==> a[i]->Opened_p.kind
            != a[j]->Opened_p.kind
}

/// So of the same packets among the acts `a`, `g`'s with recovery's taken out and put elsewhere.
pub(crate) proof fn lemma_apart_back(a: Seq<Act>, g: Seq<Act>, v: int, u: int, n: int, s: int)
    requires
        strip(a) == strip(g),
        0 <= n < s < g.len() && !is_rec(g[n]) && !is_rec(g[s]),
        0 <= v < u < a.len() && !is_rec(a[v]) && !is_rec(a[u]),
        strip(a.take(v)) == strip(g.take(n)),
        strip(a.take(u)) == strip(g.take(s)),
        acks_apart(g, n, s),
        forall|t: int| v <= t <= u && !is_rec(#[trigger] a[t]) ==> a[t] is Opened,
    ensures
        acks_apart(a, v, u),
{
    assert forall|i: int, j: int|
        v <= i < j <= u && !is_rec(#[trigger] a[i]) && !is_rec(#[trigger] a[j]) && !ackless_act(a[i]) && !ackless_act(a[j]) implies a[i]->Opened_p.kind
        != a[j]->Opened_p.kind by {
        assert(a[i] is Opened && a[j] is Opened);
        let ki = lemma_back(a, g, v, n, i);
        if i == v {
            lemma_back_same(g, ki, n, a, i);
        }
        let kj = lemma_back(a, g, i, ki, j);
        let k2 = lemma_back(a, g, u, s, j);
        lemma_back_same(g, k2, kj, a, j);
        if j == u {
            lemma_back_same(g, kj, s, a, j);
        }
        assert(n <= ki < kj <= s);
        assert(blank(g[ki]) == blank(a[i]) && blank(g[kj]) == blank(a[j]));
        assert(g[ki] is Opened && g[kj] is Opened && g[ki]->Opened_p == a[i]->Opened_p && g[kj]->Opened_p == a[j]->Opened_p);
        assert(!ackless_act(g[ki]) && !ackless_act(g[kj]));
    }
}

/// So of the unit's acts `ys`, which are `a`'s from `len` on.
pub(crate) proof fn lemma_apart_shift(a: Seq<Act>, ys: Seq<Act>, len: int, u: int)
    requires
        0 <= len <= u < a.len(),
        u - len < ys.len(),
        acks_apart(a, len, u),
        forall|i: int| 0 <= i <= u - len ==> #[trigger] ys[i] == a[len + i],
    ensures
        acks_apart(ys, 0, u - len),
{
    assert forall|i: int, j: int|
        0 <= i < j <= u - len && !is_rec(#[trigger] ys[i]) && !is_rec(#[trigger] ys[j]) && !ackless_act(ys[i]) && !ackless_act(ys[j]) implies ys[
        i]->Opened_p.kind != ys[j]->Opened_p.kind by {
        assert(ys[i] == a[len + i] && ys[j] == a[len + j]);
    }
}

/// A history that another goes on from by no frame: the same round trip.
proof fn lemma_idle_same(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
        ld_ok(n),
        homed(n, 0),
    ensures
        o.now_state().v.rtt[0] == n.now_state().v.rtt[0],
{
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    assert(o.now_state() == n.at(i) && 0 <= i <= j && forall|v: int| i <= v < j ==> no_frames((#[trigger] n.steps[v]).act)) by {
        reveal(ld_idle);
        lemma_prefix_run(o, n);
    }
    lemma_idle_rtt(n, i, j);
    assert(n.at(j) == n.now_state());
}

/// Entries whose packets acknowledge nothing of space `k`, and answer no challenge, leave what is in flight there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_space_since(o: LdRun, r: LdRun, log: Seq<TlsCall>, n0: int, v: int, now: u64, k: PacketKind)
    requires
        0 <= n0 <= v <= log.len(),
        log_ran(o, r, log.take(v), n0 as nat, now),
        ld_ok(r) && homed(r, 0),
        !given_up(r.now_state(), k),
        forall|u: int, i: int|
            n0 <= u < v && log[u] is Got && 0 <= i < log[u]->Got_p.frames.len() ==> !((#[trigger] log[u]->Got_p.frames[i]) is PathResponse) && (log[u]->Got_p.frames[
                i] is Ack ==> log[u]->Got_p.kind != k),
    ensures
        o.now_state().fl[sp(k)] == r.now_state().fl[sp(k)],
        !given_up(o.now_state(), k),
    decreases v,
{
    reveal_with_fuel(log_ran, 1);
    let b = log.take(v);
    if v <= n0 {
        lemma_idle_kept(o, r, k);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), n0 as nat, now) && #[trigger] entry_ran(m, r, b.drop_last(), b.last(), now);
        assert(b.drop_last() =~= log.take(v - 1) && b.last() == log[v - 1]);
        if log[v - 1] is Got {
            let p = log[v - 1]->Got_p;
            let xs = of_kind(p.kind, p.frames);
            let tp = ack_tp_in(log.take(v - 1).take(log[v - 1]->Got_seen as int));
            assert(no_answer(xs)) by {
                assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]).1 is PathResponse) by {
                    assert(xs[i] == (p.kind, p.frames[i]));
                }
            }
            assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1 is Ack implies xs[i].0 != k by {
                assert(xs[i] == (p.kind, p.frames[i]));
            }
            lemma_frames_kept(m, r, xs, k, now, tp);
        } else {
            lemma_idle_kept(m, r, k);
        }
        lemma_space_since(o, m, log, n0, v - 1, now, k);
    }
}

/// The packet `t` of the log's acts, at entry `u`, before which recovery was at `m` and after which at `r`: the estimate after it.
#[verifier::spinoff_prover]
proof fn lemma_spaced_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>,
    ys: Seq<Act>, u: int, t: int, m: LdRun, r: LdRun, now: u64, x: Addr, at: int, rd: int, cnt: nat)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        all_judged(h, q),
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        s.q.log.len() <= u < n.q.log.len(),
        n.q.log.take(s.q.log.len() as int) == s.q.log,
        forall|v: int| s.q.log.len() <= v < n.q.log.len() ==> !((#[trigger] n.q.log[v]) is Fed),
        acts_ok(cfg.chains, l.tp, n.q.log),
        ran_ok(n.q.log, n.q.tls),
        n.q.tls.cfg == cfg.chains && n.q.tls.tp == l.tp,
        n.q.log[u] is Got,
        ys == log_acts(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt),
        log_acts(n.q.log, s.q.log.len() as int, u, at, rd, cnt).len() == t,
        0 <= t < ys.len(),
        ys[t]->Opened_p == n.q.log[u]->Got_p,
        forall|v: int| 0 <= v <= t ==> (#[trigger] ys[v]) is Opened,
        forall|v: int| 0 <= v < ys.len() ==> home_act(h, #[trigger] ys[v], x),
        acks_apart(ys, 0, t),
        log_ran(s.q.h3s.conn.ld, m, n.q.log.take(u), s.q.log.len(), now),
        entry_ran(m, r, n.q.log.take(u), n.q.log[u], now),
        ld_ok(m) && homed(m, 0) && ld_ok(r) && homed(r, 0),
        m.now_state().v.rtt[0] == rtt(h, cfg, l, put_all(q, ys.take(t)), x),
    ensures
        r.now_state().v.rtt[0] == rtt(h, cfg, l, put_all(q, ys.take(t + 1)), x),
{
    let (log, e) = (n.q.log, s.q.h3s.conn.ld);
    let p = log[u]->Got_p;
    let f = p.frames.len() as int;
    let seen = log[u]->Got_seen as int;
    lemma_slot_log(h, cfg, l, q, s.q, n.q, d, rnd, ev, now, u);
    let tp = ack_tp_in(log.take(seen));
    assert(log.take(u).take(seen) =~= log.take(seen));
    assert(p.frames.take(f) =~= p.frames);
    assert(ys[t] is Opened);
    if exists|v: int| 0 <= v < f && (#[trigger] p.frames[v]) is Ack {
        assert(!ackless_act(ys[t]));
        assert forall|v: int| 0 <= v < t && !ackless_act(#[trigger] ys[v]) implies ys[v]->Opened_p.kind != p.kind by {
            assert(ys[v] is Opened && ys[t] is Opened);
        }
    }
    lemma_call_close(h, cfg, l, q, s, ys, t, log, n.q.tls, m, r, f, p, now, x, at, rd, cnt, u, tp);
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(q.len() > 0 && (q[0] is Opened || q[0] is Refused)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    let zs = ys.take(t);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Opened && home_act(h, zs[v], x) by {
        assert(zs[v] == ys[v]);
    }
    lemma_opened_only(h, cfg, l, q, zs, x);
    let q2 = put_all(q, zs);
    let y = moved(q2, ys[t]);
    assert(y is Opened && y->Opened_p == p && home_act(h, y, x));
    assert(cut_to(y, f) == y);
    let q3 = q2.push(y);
    assert(put_all(q, ys.take(t + 1)) == q3) by {
        assert(ys.take(t + 1).drop_last() =~= zs && ys.take(t + 1).last() == ys[t]);
    }
    lemma_home_push(h, q2, y, x);
    lemma_home_path(h, cfg, l, q2, x);
    assert(q3.drop_last() =~= q2 && q3.last() == y);
    assert(rtt(h, cfg, l, q3, x) == rtt_acked(h, cfg, l, q2, y, f, x));
}

/// Loss recovery's estimate as far as the entry `v` of the call's log, no later than the closing packet's, `kc`, is the one that the acts
/// without recovery's give of the packets taken until then.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_spaced_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand,
    ev: Seq<AppEvent>, ys: Seq<Act>, w: int, kc: int, v: int, r: LdRun, now: u64, x: Addr, at: int, rd: int, cnt: nat)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        all_judged(h, q),
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        s.q.log.len() <= v <= kc <= n.q.log.len(),
        n.q.log.take(s.q.log.len() as int) == s.q.log,
        forall|u: int| s.q.log.len() <= u < n.q.log.len() ==> !((#[trigger] n.q.log[u]) is Fed),
        acts_ok(cfg.chains, l.tp, n.q.log),
        ran_ok(n.q.log, n.q.tls),
        n.q.tls.cfg == cfg.chains && n.q.tls.tp == l.tp,
        ys == log_acts(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt),
        log_acts(n.q.log, s.q.log.len() as int, kc, at, rd, cnt).len() == w,
        0 <= w < ys.len(),
        forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened,
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        acks_apart(ys, 0, w),
        log_ran(s.q.h3s.conn.ld, r, n.q.log.take(v), s.q.log.len(), now),
        ld_ok(r) && homed(r, 0),
    ensures
        r.now_state().v.rtt[0] == rtt(h, cfg, l, put_all(q, ys.take(log_acts(n.q.log, s.q.log.len() as int, v, at, rd, cnt).len() as int)), x),
    decreases v,
{
    let (log, e, n0) = (n.q.log, s.q.h3s.conn.ld, s.q.log.len() as int);
    let b = log.take(v);
    if v <= n0 {
        assert(log_acts(log, n0, v, at, rd, cnt).len() == 0);
        assert(log_ran(e, r, b, n0 as nat, now));
        lemma_spaced_start(h, cfg, l, q, s, ys, b, r, now, x);
    } else {
        let u = v - 1;
        let m = lemma_ran_last(e, r, log, n0, v, now);
        lemma_spaced_rtt(h, cfg, l, q, s, n, d, rnd, ev, ys, w, kc, u, m, now, x, at, rd, cnt);
        let t = log_acts(log, n0, u, at, rd, cnt).len() as int;
        if kept(log[u]) {
            lemma_spaced_at(log, n0, ys, w, kc, u, at, rd, cnt);
            assert(acks_apart(ys, 0, t));
            lemma_spaced_step(h, cfg, l, q, s, n, d, rnd, ev, ys, u, t, m, r, now, x, at, rd, cnt);
        } else {
            assert(log_acts(log, n0, v, at, rd, cnt).len() == t);
            assert(!(log[u] is Got));
            lemma_idle_same(m, r);
        }
    }
}

/// Before any entry of the call: the estimate is the slot's, which the acts before give.
#[verifier::spinoff_prover]
proof fn lemma_spaced_start(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, ys: Seq<Act>, b: Seq<TlsCall>, r: LdRun, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        b.len() <= s.q.log.len(),
        log_ran(s.q.h3s.conn.ld, r, b, s.q.log.len(), now),
        ld_ok(r) && homed(r, 0),
    ensures
        r.now_state().v.rtt[0] == rtt(h, cfg, l, put_all(q, ys.take(0)), x),
{
    let e = s.q.h3s.conn.ld;
    reveal_with_fuel(log_ran, 1);
    assert(ys.take(0) =~= Seq::<Act>::empty());
    assert(put_all(q, ys.take(0)) == q);
    lemma_idle_same(e, r);
    assert(sync(h, cfg, l, q, e.now_state(), 0, x)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    reveal(sync);
}

/// The history before the last entry of those that took it to `r`.
#[verifier::spinoff_prover]
proof fn lemma_ran_last(o: LdRun, r: LdRun, log: Seq<TlsCall>, n0: int, v: int, now: u64) -> (m: LdRun)
    requires
        0 <= n0 < v <= log.len(),
        log_ran(o, r, log.take(v), n0 as nat, now),
        ld_ok(r) && homed(r, 0),
    ensures
        log_ran(o, m, log.take(v - 1), n0 as nat, now),
        entry_ran(m, r, log.take(v - 1), log[v - 1], now),
        ld_ok(m) && homed(m, 0),
{
    reveal_with_fuel(log_ran, 1);
    let b = log.take(v);
    let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), n0 as nat, now) && #[trigger] entry_ran(m, r, b.drop_last(), b.last(), now);
    assert(b.drop_last() =~= log.take(v - 1) && b.last() == log[v - 1]);
    let u = v - 1;
    if log[u] is Got {
        let p = log[u]->Got_p;
        lemma_frames_grew(m, r, of_kind(p.kind, p.frames), now, ack_tp_in(log.take(u).take(log[u]->Got_seen as int)));
    } else {
        lemma_idle_grew(m, r);
    }
    lemma_part(m, r);
    m
}

/// A kept entry before the closing packet's is one of the packets before it.
#[verifier::spinoff_prover]
proof fn lemma_spaced_at(log: Seq<TlsCall>, n0: int, ys: Seq<Act>, w: int, kc: int, u: int, at: int, rd: int, cnt: nat)
    requires
        0 <= n0 <= u < kc <= log.len(),
        kept(log[u]),
        forall|v: int| n0 <= v < log.len() ==> !((#[trigger] log[v]) is Fed),
        ys == log_acts(log, n0, log.len() as int, at, rd, cnt),
        log_acts(log, n0, kc, at, rd, cnt).len() == w,
        0 <= w < ys.len(),
        forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened,
    ensures
        ({
            let t = log_acts(log, n0, u, at, rd, cnt).len() as int;
            &&& log[u] is Got
            &&& 0 <= t < w
            &&& ys[t]->Opened_p == log[u]->Got_p
            &&& log_acts(log, n0, u + 1, at, rd, cnt).len() == t + 1
        }),
{
    let t = log_acts(log, n0, u, at, rd, cnt).len() as int;
    lemma_acts_at(log, n0, u, at, rd, cnt, log.len() as int);
    lemma_log_longer(log, n0, u + 1, kc, at, rd, cnt);
    assert(log_acts(log, n0, u + 1, at, rd, cnt).len() == t + 1);
    assert(ys[t] is Opened);
    assert(ys[t] == act_of(log[u], at, rd, seen_acts(log, n0, log[u], cnt)));
}

} // verus!
