//! A datagram that ends its connection (row mm-quits-settled): the packets it brought in front of the one that ended the connection were
//! taken by an open connection, so their entries of the log weave loss recovery's acts into the life as a datagram's of an open connection
//! do (`home_log::Rx`), over the history as it stood before the ending packet (`qs_ran::cut_at`). `woven::whole_one` does not yet say so of
//! such a unit (docs/areas/cl-weave.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged};
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::delivered;
use crate::heard::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_near::*;
use crate::home_run::*;
use crate::judged_run::*;
use crate::late::given_too;
use crate::master::*;
use crate::recs::*;
use crate::ruling::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{lemma_frames_grew, lemma_idle_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::lemma_lossless_none;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, sents};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_steps_kept;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::qsg::cuts::lemma_receive_cut;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::{lemma_on_grew, lemma_recs_receive};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::{lemma_went_receive, lone};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::receive_step;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, bad_ok, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use tls::config::SpecCertChain;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
use quictls::glue::TlsCall;

verus! {

/// A history that another went on from is as good as that one: each step allowed, on the one path, none resetting it.
pub proof fn lemma_before_kept(n: LdRun, o: LdRun, z: PathId)
    requires
        n.grew(o),
        ld_ok(n),
        homed(n, z),
    ensures
        ld_ok(o),
        homed(o, z),
{
    reveal(LdRun::grew);
    let k = o.steps.len() as int;
    assert(k <= n.steps.len());
    assert forall|i: int| 0 <= i < k implies #[trigger] o.steps[i] == n.steps[i] by {
        assert(n.steps.subrange(0, k)[i] == n.steps[i]);
    }
    assert(ld_ok(o)) by {
        reveal(ld_ok);
        assert forall|i: int| 0 <= i < k implies quic::api_spec::ld_run::ready(o.steps.take(i), (#[trigger] o.steps[i]).act)
            && quic::api_spec::ld_run::ld_step(o.at(i), o.steps[i].act, o.steps[i].to) && quic::api_spec::ld_run::ld_fit(o.steps[i].to) by {
            assert(o.steps.take(i) =~= n.steps.take(i));
            assert(o.steps[i] == n.steps[i]);
            assert(o.at(i) == n.at(i)) by {
                if i > 0 {
                    assert(o.steps[i - 1] == n.steps[i - 1]);
                }
            }
        }
    }
    assert(homed(o, z)) by {
        reveal(homed);
        assert forall|i: int| 0 <= i < k implies homely((#[trigger] o.steps[i]).act, z) by {
            assert(o.steps[i] == n.steps[i]);
        }
    }
}

/// The history after the ending packet `log[j]` went on from the one before it.
pub proof fn lemma_cut_grew(e: LdRun, r: LdRun, log: Seq<TlsCall>, i: nat, now: u64, j: int, z: LdRun)
    requires
        cut_at(e, r, log, i, now, j, z),
    ensures
        r.grew(z),
        z.grew(e),
{
    lemma_ran_grew(e, z, log.take(j), i, now);
    if j == log.len() {
        lemma_idle_grew(z, r);
    } else {
        let t = log[j];
        let q = t->Got_p;
        let xs = of_kind(q.kind, q.frames);
        let tp = ack_tp_in(log.take(j).take(t->Got_seen as int));
        assert(t is Got && ld_upto(z, r, xs, now, tp));
        reveal(ld_upto);
        let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(z, r, #[trigger] xs.take(f), now, tp);
        lemma_frames_grew(z, r, xs.take(f), now, tp);
    }
}

/// The acts of the first `j` entries of a log are the first of those of all of it.
proof fn lemma_log_acts_take(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int, k: int, j: int, at: int, rd: int, m: nat)
    requires
        acts_ok(cfg, tp, log),
        0 <= n,
        0 <= k <= j <= log.len(),
    ensures
        log_acts(log.take(j), n, k, at, rd, m) == log_acts(log, n, k, at, rd, m),
    decreases k,
{
    if k > n && k > 0 {
        lemma_log_acts_take(cfg, tp, log, n, k - 1, j, at, rd, m);
        let e = log[k - 1];
        assert(log.take(j)[k - 1] == e);
        assert(may_follow(cfg, tp, log.take(k - 1), e)) by {
            reveal(acts_ok);
        }
        assert(seen_acts(log.take(j), n, e, m) == seen_acts(log, n, e, m)) by {
            assert(log.take(j).take(n) =~= log.take(n));
            match e {
                TlsCall::Got { d, off, gen, seen, p } => {
                    assert(seen <= k - 1) by {
                        reveal(got_ok);
                        reveal(may_take);
                    }
                    assert(log.take(j).take(seen as int) =~= log.take(seen as int));
                },
                TlsCall::Bad { d, off, gen, seen, code, p } => {
                    assert(seen <= k - 1) by {
                        reveal(bad_ok);
                        reveal(may_take);
                    }
                    assert(log.take(j).take(seen as int) =~= log.take(seen as int));
                },
                _ => {},
            }
        }
    }
}

/// The log of the call that ended it, up to the ending packet, over the history before that packet: what `home_log` asks of the two.
proof fn lemma_cut_runs(g: Rx, e: LdRun, r: LdRun, log: Seq<TlsCall>, srv: tls::api_spec::SpecTls, j: int)
    requires
        // the call, and the history before the ending packet
        cut_at(e, r, log, g.n0, g.now, j, g.r),
        ld_ok(r),
        homed(r, 0),
        unreset(e),
        g.m == e && g.o == e.steps.len() && g.log == log.take(j) && g.p == 0,
        one_addr(g.addrs, 0, g.x),
        // its entries in front of the ending one
        forall|k: int| g.n0 <= k < j && (#[trigger] log[k]) is Got ==> no_reply(log[k]->Got_p.frames),
        forall|k: int| g.n0 <= k < j && (#[trigger] log[k]) is Fed ==> log[k]->Fed_rand == tls_rand(g.h, g.rd),
        homebody(g.h, log_acts(log, g.n0 as int, j, g.at, g.rd, g.cnt), g.x),
        acts_ok(g.cfg.chains, g.l.tp, log),
        ran_ok(log, srv),
        srv.cfg == g.cfg.chains && srv.tp == g.l.tp,
    ensures
        g.rx_runs(),
        log_ran(g.m, g.r, g.log, g.n0, g.now),
        g.all() == log_acts(log, g.n0 as int, j, g.at, g.rd, g.cnt),
        g.r.grew(e),
        r.grew(g.r),
{
    let (z, o, lg, n0) = (g.r, g.o, g.log, g.n0);
    let (cfg, l) = (g.cfg, g.l);
    assert(n0 <= j <= log.len() && log_ran(e, z, lg, n0, g.now));
    lemma_cut_grew(e, r, log, n0, g.now, j, z);
    lemma_before_kept(r, z, 0);
    assert forall|k: int| n0 <= k < lg.len() && (#[trigger] lg[k]) is Got implies no_reply(lg[k]->Got_p.frames) by {
        assert(lg[k] == log[k]);
    }
    lemma_ran_unreset(e, z, lg, n0, g.now);
    lemma_slot_zero();
    lemma_steps_kept(e, z, r);
    assert forall|k: int| 0 <= k <= j implies #[trigger] log_acts(lg, n0 as int, k, g.at, g.rd, g.cnt) == log_acts(log, n0 as int, k, g.at, g.rd, g.cnt) by {
        lemma_log_acts_take(cfg.chains, l.tp, log, n0 as int, k, j, g.at, g.rd, g.cnt);
    }
    assert(g.all() == log_acts(log, n0 as int, j, g.at, g.rd, g.cnt));
    lemma_lossless_none(e, o);
    lemma_grew_refl(e);
    assert(acts_ok(cfg.chains, l.tp, lg)) by {
        reveal(acts_ok);
        assert forall|i: int| 0 <= i < lg.len() implies may_follow(cfg.chains, l.tp, lg.take(i), #[trigger] lg[i]) by {
            assert(lg.take(i) =~= log.take(i));
            assert(lg[i] == log[i]);
        }
    }
    assert forall|k: int| 0 <= k <= lg.len() implies tls_fold(cfg.chains, l.tp, #[trigger] lg.take(k)).1 == answers(lg.take(k)) by {
        assert(lg.take(k) =~= log.take(k));
        lemma_answered_at(log, srv, k);
    }
    assert forall|k: int| n0 <= k < lg.len() && (#[trigger] lg[k]) is Fed implies lg[k]->Fed_rand == tls_rand(g.h, g.rd) by {
        assert(lg[k] == log[k]);
    }
    reveal(Rx::rx_runs);
}

/// A datagram that ends the connection of slot `c` has a history before the packet that did (`woven::cut_ld`): allowed, on the one
/// path, going on from the connection's, and no packet sent in it or after it.
pub proof fn lemma_cut_there(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        delivered(old, c, d, from, now, rnd, new),
        ending_unit(old, new, c),
        one_addr(old.slots[c].addrs, 0, from),
        lone(old.slots[c].q, 0),
        old.slots[c].q.h3s.conn.rs is Some,
    ensures
        ({
            let z = cut_ld(old, now, new, c);
            let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
            &&& cut_history(old, now, new, c, z)
            &&& ld_ok(r) && homed(r, 0)
            &&& ld_ok(z) && homed(z, 0)
            &&& r.grew(z) && z.grew(e)
            &&& sents(r.steps) == sents(e.steps)
            &&& sents(z.steps) == sents(e.steps)
            &&& log_ext(old.slots[c].q.log, new.slots[c].q.log)
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
    assert(path == 0) by {
        assert(old.slots[c].addrs.contains_key(0));
    }
    lemma_receive_cut(p, d, path, now, rnd, q, ev);
    lemma_went_receive(p, d, path, now, rnd, q, ev);
    lemma_recs_receive(p, d, path, now, rnd, q, ev);
    lemma_on_grew(p.h3s.conn, q.h3s.conn);
    lemma_slot_zero();
    let (e, r, t) = (p.h3s.conn.ld, q.h3s.conn.ld, clamped(now, p.h3s.conn.now));
    assert(exists|z: LdRun| #[trigger] cut_history(old, now, new, c, z)) by {
        reveal(log_cut);
        let (j, z) = choose|j: int, z: LdRun| #[trigger] cut_at(e, r, q.log, p.log.len(), t, j, z);
        assert(cut_before(old, now, new, c, j, z));
        assert(cut_history(old, now, new, c, z));
    }
    let z = cut_ld(old, now, new, c);
    assert(cut_history(old, now, new, c, z));
    let j = choose|j: int| #[trigger] cut_before(old, now, new, c, j, z);
    lemma_cut_grew(e, r, q.log, p.log.len(), t, j, z);
    assert(ld_ok(r) && homed(r, 0)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    lemma_before_kept(r, z, 0);
    lemma_steps_kept(e, z, r);
    let (m, n, k) = (e.steps.len() as int, z.steps.len() as int, r.steps.len() as int);
    assert(z.steps.take(m) =~= e.steps && r.steps.take(n) =~= z.steps) by {
        reveal(LdRun::grew);
    }
    assert(z.steps.take(n) =~= z.steps);
    assert(r.steps.take(k) =~= r.steps);
    lemma_sents_grow(z.steps, m, n);
    lemma_sents_grow(r.steps, n, k);
    let s0 = sents(e.steps);
    assert(s0.take(s0.len() as int) =~= s0);
    assert(sents(z.steps).take(s0.len() as int) =~= sents(z.steps));
}

/// A history between two that sent the same sent that too.
proof fn lemma_sents_between(e: LdRun, z: LdRun, r: LdRun)
    requires
        z.grew(e),
        r.grew(z),
        sents(r.steps) == sents(e.steps),
    ensures
        sents(z.steps) == sents(e.steps),
        sents(z.steps.take(e.steps.len() as int)) == sents(z.steps),
{
    lemma_steps_kept(e, z, r);
    let (o, m, n) = (e.steps.len() as int, z.steps.len() as int, r.steps.len() as int);
    assert(z.steps.take(o) =~= e.steps);
    assert(r.steps.take(m) =~= z.steps);
    assert(r.steps.take(n) =~= r.steps);
    assert(z.steps.take(m) =~= z.steps);
    lemma_sents_grow(z.steps, o, m);
    lemma_sents_grow(r.steps, m, n);
    let c = sents(e.steps);
    assert(c.take(c.len() as int) =~= c);
    assert(sents(z.steps).take(c.len() as int) =~= sents(z.steps));
}

/// The acts before the datagram, over the history before the ending packet: `home_log`'s start.
proof fn lemma_cut_begun(g: Rx, e: LdRun, r: LdRun, log: Seq<TlsCall>, j: int)
    requires
        sync(g.h, g.cfg, g.l, g.b, e.now_state(), 0, g.x),
        g.b.len() > 0 && (g.b[0] is Opened || g.b[0] is Refused),
        time_of(g.h, g.b) == g.now,
        e.now_state().clock <= g.now,
        given_too(g.h, g.cfg, g.l, g.b, e.now_state()),
        all_judged(g.h, g.b),
        agrees(g.b, e, e.steps.len() as int),
        tied(sents(e.steps), flights(g.h, g.b), g.addrs),
        apart_all(pkts(g.h, g.b)),
        homebody(g.h, g.b, g.x),
        tls(g.h, g.cfg, g.l, g.b) == tls_fold(g.cfg.chains, g.l.tp, log.take(g.n0 as int)),
        g.r.grew(e),
        r.grew(g.r),
        // the call sent nothing
        sents(r.steps) == sents(e.steps),
        g.o == e.steps.len() && g.log == log.take(j) && g.p == 0 && g.n0 <= j <= log.len(),
    ensures
        g.begun(),
        g.time() == g.now,
{
    let (z, o, lg, a, n0) = (g.r, g.o, g.log, g.b, g.n0);
    let (h, addrs, t) = (g.h, g.addrs, g.now);
    lemma_slot_zero();
    assert(z.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    assert(g.time() == t);
    lemma_agrees_grew(a, e, z);
    lemma_sents_between(e, z, r);
    assert(lg.take(n0 as int) =~= log.take(n0 as int));
    reveal(Rx::begun);
}

/// The entries woven, from a log and a start that `home_log` takes.
proof fn lemma_cut_end(g: Rx)
    requires
        g.rx_runs(),
        g.begun(),
        log_ran(g.m, g.r, g.log, g.n0, g.now),
    ensures
        ({
            let b = woven(g.r, g.addrs, false, g.o, g.b, g.all());
            &&& sync(g.h, g.cfg, g.l, b, g.r.now_state(), g.z(), g.x)
            &&& all_judged(g.h, b)
            &&& b.len() > 0 && (b[0] is Opened || b[0] is Refused)
            &&& time_of(g.h, b) == g.time()
        }),
{
    let n = g.log.len() as int;
    lemma_unit_level(g);
    assert(g.cut(n, g.r)) by {
        lemma_grew_refl(g.r);
        assert(g.log.take(n) =~= g.log);
        reveal(Rx::rx_runs);
        reveal(Rx::cut);
    }
    lemma_level(g, n, g.r);
    let w = g.laid(n);
    assert(run_acts(g.r, g.addrs, g.r.steps.len() as int, g.r.steps.len() as int) =~= Seq::<Act>::empty());
    assert(woven(g.r, g.addrs, false, g.o, g.b, g.all()) =~= w);
    assert(all_judged(g.h, w)) by {
        reveal(Rx::level);
    }
}

/// The entries of an ending datagram in front of its ending packet are woven into the life as a datagram's of an open connection are: the
/// history before that packet is in step with the acts.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_laid(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, z: LdRun, a: Seq<Act>, addrs: Map<PathId, Addr>,
    n0: nat, log: Seq<TlsCall>, srv: tls::api_spec::SpecTls, x: Addr, at: int, rd: int, cnt: nat, j: int, t: u64)
    requires
        // the connection, open, before the datagram
        sync(h, cfg, l, a, e.now_state(), 0, x),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        time_of(h, a) == t,
        e.now_state().clock <= t,
        unreset(e),
        given_too(h, cfg, l, a, e.now_state()),
        all_judged(h, a),
        agrees(a, e, e.steps.len() as int),
        tied(sents(e.steps), flights(h, a), addrs),
        apart_all(pkts(h, a)),
        homebody(h, a, x),
        one_addr(addrs, 0, x),
        tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, log.take(n0 as int)),
        // the call that ended it, which sent nothing
        cut_at(e, r, log, n0, t, j, z),
        ld_ok(r),
        homed(r, 0),
        sents(r.steps) == sents(e.steps),
        // its entries in front of the ending one
        forall|k: int| n0 <= k < j && (#[trigger] log[k]) is Got ==> no_reply(log[k]->Got_p.frames),
        forall|k: int| n0 <= k < j && (#[trigger] log[k]) is Fed ==> log[k]->Fed_rand == tls_rand(h, rd),
        homebody(h, log_acts(log, n0 as int, j, at, rd, cnt), x),
        // the log
        acts_ok(cfg.chains, l.tp, log),
        ran_ok(log, srv),
        srv.cfg == cfg.chains && srv.tp == l.tp,
    ensures
        ({
            let b = woven(z, addrs, false, e.steps.len() as int, a, log_acts(log, n0 as int, j, at, rd, cnt));
            &&& sync(h, cfg, l, b, z.now_state(), 0, x)
            &&& all_judged(h, b)
            &&& b.len() > 0 && (b[0] is Opened || b[0] is Refused)
            &&& time_of(h, b) == t
        }),
{
    let o = e.steps.len() as int;
    let g = Rx { h, cfg, l, r: z, addrs, p: 0, x, o, b: a, m: e, log: log.take(j), n0, at, rd, cnt, now: t };
    lemma_cut_runs(g, e, r, log, srv, j);
    lemma_cut_begun(g, e, r, log, j);
    lemma_cut_end(g);
    lemma_slot_zero();
}

} // verus!
