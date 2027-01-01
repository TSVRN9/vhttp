//! `gone_tls`'s other case: TLS failed in a call that took packets of a connection that was there, one of which may have acknowledged.
//! Every frame of every packet ran before TLS was read (quictls `lemma_full_receive`), so what recovery made of them all is among the whole
//! life's acts (`woven::uncut`), and the round trip there is the server's (`lemma_full_est`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::ending_heard::cuts_here;
use crate::exact::*;
use crate::gone_told::*;
use crate::gone_kept::*;
use crate::heard::*;
use crate::heard_step::act_of;
use crate::home::*;
use crate::home_end::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::homed;
use quic::api_spec::ld_run::{clamped, ld_ok, LdRun};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{fold_ok, ran_ok, tls_fold};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;

verus! {

/// The one packet, `a[j]`, TLS failed on or before, of the last datagram opened or not, that may have had a frame the round trip could be
/// read off (`gone_tls::mild`): all else of its datagram, and all opened after it, had none. An earlier datagram
/// was opened before it. A 1-RTT one was taken when the handshake had been complete before the turn: so it was not one kept from before
/// (`held_back`), which the pump takes under other steps.
#[verifier::opaque]
pub open spec fn lone_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    exists|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| 0 <= i < a.len() && i != j && (#[trigger] a[i]) is Opened
            && (j < i || a[i]->Opened_at == a[j]->Opened_at) ==> crate::gone_tls::mild(a[i]))
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened && a[i]->Opened_at != a[j]->Opened_at) && (a[j]->Opened_p.kind is OneRtt ==> hs_complete(h, cfg, l, before_tick(a.take(j))))
}

/// TLS and loss recovery of the slot `s`, open, as the acts `f` of its life give them.
#[verifier::opaque]
pub open spec fn lone_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, s: SpecSlot, now: u64, x: Addr) -> bool {
    &&& ran_ok(s.q.log, s.q.tls)
    &&& s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp
    &&& tls(h, cfg, l, f) == tls_fold(cfg.chains, l.tp, s.q.log)
    &&& tls_fold(cfg.chains, l.tp, s.q.log).2 is None
    &&& counts_seen(h, cfg, l, f, s, now, x)
    &&& s.q.h3s.conn.rs is Some && s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now
}

/// TLS after the call is what its log says.
proof fn lemma_lone_failed(cs: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, o: SpecQuicServer, n: SpecQuicServer)
    requires
        ran_ok(o.log, o.tls),
        o.tls.cfg == cs && o.tls.tp == tp,
        tls_fold(cs, tp, o.log).2 is None,
        tls_fold(cs, tp, n.log).2 is Some,
    ensures
        quictls::qsg::cuts::failed_in(cs, tp, o, n),
{
    assert(fold_ok(o.log, o.tls)) by {
        reveal(ran_ok);
    }
    reveal(quictls::qsg::cuts::failed_in);
}

/// A datagram whose call TLS failed in, and that so ended the connection: every frame of its packets was processed first, so loss
/// recovery's history in the whole life is the one the call left but for steps that no frame took.
#[verifier::spinoff_prover]
proof fn lemma_full_cut(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer,
    cs: Seq<tls::config::SpecCertChain>, tp: Seq<u8>)
    requires
        delivered(old, c, d, from, now, rnd, new),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ran_ok(old.slots[c].q.log, old.slots[c].q.tls),
        old.slots[c].q.tls.cfg == cs && old.slots[c].q.tls.tp == tp,
        tls_fold(cs, tp, old.slots[c].q.log).2 is None,
        tls_fold(cs, tp, new.slots[c].q.log).2 is Some,
    ensures
        uncut(old, now, new, c, cut_ld(old, now, new, c)),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_lone_failed(cs, tp, p, q);
    let (path, ev) = choose|path: quic::datagram::PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
    quictls::qsg::cuts::lemma_full_receive(p, d, path, now, rnd, q, ev, cs, tp);
    let r = q.h3s.conn.ld;
    lemma_idle_refl(r);
    assert(p.log.len() <= q.log.len()) by {
        reveal(log_ext);
    }
    assert(q.log.take(q.log.len() as int) =~= q.log);
    assert(cut_at(p.h3s.conn.ld, r, q.log, p.log.len(), clamped(now, p.h3s.conn.now), q.log.len() as int, r));
    assert(uncut(old, now, new, c, r));
}

/// Acts that open nothing after `a` leave the round trip.
#[verifier::spinoff_prover]
proof fn lemma_put_est(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, us: Seq<Act>, x: Addr)
    requires
        crate::gone_tls::said_only(us),
        homebody(h, put_all(a, us), x),
    ensures
        crate::gone_tls::same_est(rtt(h, cfg, l, put_all(a, us), x), rtt(h, cfg, l, a, x)),
{
    reveal(crate::gone_tls::said_only);
    let f = put_all(a, us);
    lemma_put_all_at(a, us);
    assert(crate::gone_tls::mild_from(f, a.len() as int)) by {
        assert forall|v: int| a.len() <= v < f.len() implies crate::gone_tls::mild(#[trigger] f[v]) by {
            let i = v - a.len();
            assert(!(us[i] is Opened));
            assert(crate::strip::blank(f[a.len() + i]) == crate::strip::blank(us[i]));
        }
    }
    crate::gone_tls::lemma_mild_rtt(h, cfg, l, f, a.len() as int, x);
}

/// A life that a unit cut is woven from what it was by the history before the ending packet.
#[verifier::spinoff_prover]
proof fn lemma_cut_whole_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            whole_of(run, units, i + 1)[j] == woven(weave_ld(old, u, new, c), new.slots[c].addrs, false, old.slots[c].q.h3s.conn.ld.steps.len() as int,
                whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, whole_of(run, units, i), j);
}

/// ... so the round trip it left is the whole life's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_full_est(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr, us: Seq<Act>, at: int, rd: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        at == run[i].hist.len(),
        rd == draw_ix(run[i].hist),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        units[i] is Datagram,
        cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        homebody(h, whole_of(run, units, i + 1)[j], x),
        crate::gone_tls::said_only(us),
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            &&& shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
            &&& ran_ok(p.log, p.tls) && p.tls.cfg == cfg.chains && p.tls.tp == ls[j].tp
            &&& tls_fold(cfg.chains, ls[j].tp, p.log).2 is None
            &&& tls_fold(cfg.chains, ls[j].tp, q.log).2 is Some
            &&& w2.ls[j].acts == w.ls[j].acts + (log_acts(q.log, p.log.len() as int, q.log.len() as int, at, rd, w.ls[j].acts.len()) + us)
        }),
    ensures
        crate::gone_tls::same_est(run[i + 1].slots[leader(led_of(run, units, i + 1).0, j)].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j],
            whole_of(run, units, i + 1)[j], x)),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let c = leader(w2, j);
    let q = new.slots[c].q;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_full_cut(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new, cfg.chains, ls[j].tp);
    let (g, jc) = lemma_cut_facts(h, cfg, ls, run, units, i, j, x);
    let (e, r) = (old.slots[c].q.h3s.conn.ld, q.h3s.conn.ld);
    lemma_front_all(g, e, r, q.log, q.tls, jc);
    let zs = log_acts(q.log, g.n0 as int, jc, g.at, g.rd, g.cnt);
    let a = woven(g.r, g.addrs, false, g.o, g.b, zs);
    assert(xs =~= zs + us);
    assert forall|v: int| 0 <= v < us.len() implies !is_rec(#[trigger] us[v]) by {
        reveal(crate::gone_tls::said_only);
    }
    lemma_heard_shut(g.r, g.addrs, g.o, g.b, zs, us);
    lemma_cut_whole_is(h, cfg, run, units, i, j);
    assert(whole_of(run, units, i + 1)[j] == put_all(a, us));
    lemma_put_est(h, cfg, ls[j], a, us, x);
    // the last of recovery's steps are no frame's
    assert(q.log.take(jc) =~= q.log);
    crate::gone_spaced::lemma_idle_same(g.r, r);
    reveal(sync);
}

/// A kept entry's act stands where the acts of the entries before it end.
pub proof fn lemma_log_pos(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, i: int)
    requires
        0 <= n <= i < k <= log.len(),
        kept(log[i]),
    ensures
        log_acts(log, n, i, at, r, m).len() < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[log_acts(log, n, i, at, r, m).len() as int] == act_of(log[i], at, r, seen_acts(log, n, log[i], m)),
    decreases k,
{
    let xs = log_acts(log, n, k - 1, at, r, m);
    let ys = log_acts(log, n, k, at, r, m);
    assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
    assert(!kept(log[k - 1]) ==> ys == xs);
    if i < k - 1 {
        lemma_log_pos(log, n, k - 1, at, r, m, i);
        let v = log_acts(log, n, i, at, r, m).len() as int;
        assert(ys[v] == xs[v]);
    }
}

/// An opened act of a log is of one of its packets.
pub proof fn lemma_log_got(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, v: int) -> (i: int)
    requires
        0 <= n && k <= log.len(),
        0 <= v < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[v] is Opened,
    ensures
        n <= i < k && log[i] is Got,
        v == log_acts(log, n, i, at, r, m).len(),
    decreases k,
{
    let xs = log_acts(log, n, k - 1, at, r, m);
    let ys = log_acts(log, n, k, at, r, m);
    assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
    assert(!kept(log[k - 1]) ==> ys == xs);
    if v < xs.len() {
        assert(ys[v] == xs[v]);
        lemma_log_got(log, n, k - 1, at, r, m, v)
    } else {
        assert(ys[v] == act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m)));
        k - 1
    }
}

} // verus!
