//! A datagram that ended its connection, taken apart at its last packet: the whole life's acts up to it (the packets in front, loss
//! recovery's acts woven among them), the history there, and what the packet's own first frames did after (`lemma_closing_left`). So how
//! long the connection is then kept (RFC 9000 §10.2) can be read off the acts (`gone_lead`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::decided::*;
use crate::ending_heard::*;
use crate::exact::*;
use crate::gone_kept::{after_first, lemma_woven_unsent};
use crate::heard::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_end::*;
use crate::home_log::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::ld_after::lemma_frames_grew;
use quic::api_spec::ld_fate::{holds, lemma_sents_grow, sent_in};
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::*;
use quic::api_spec::ld_rtt::lemma_steps_kept;
use quic::api_spec::ld_run::{ld_ok, lemma_grew_refl, lemma_grew_trans, sents, LdRun};
use quic::api::recovery::sp;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_ran::*;
use quictls::api_spec::qs_tls::tls_fold;
use quictls::glue::TlsCall;

verus! {

/// What the acts say at a step, they say of the history that ends there.
proof fn lemma_agrees_front(a: Seq<Act>, o: LdRun, r: LdRun)
    requires
        agrees(a, r, o.steps.len() as int),
        r.grew(o),
    ensures
        agrees(a, o, o.steps.len() as int),
{
    reveal(LdRun::grew);
    reveal(agrees);
    let n = o.steps.len() as int;
    assert(r.steps.take(n) =~= o.steps);
    assert(o.steps.take(n) =~= o.steps);
    assert(r.at(n) == o.at(n));
    assert forall|k: PacketKind, pn: u64| quic::api_spec::ld_thm::spent(r, n, k, pn) implies #[trigger] quic::api_spec::ld_thm::spent(o, n, k, pn) by {}
    lemma_stepped_as(r, o, n);
    assert(all_there(a, o, n)) by {
        assert forall|k: PacketKind, pn: u64| #[trigger] sent_in(o, n, k, pn) && o.at(n).v.space_gen[sp(k)] == 0 implies decided(a, k, pn) || holds(
            o.at(n).fl[sp(k)],
            pn,
        ) by {
            assert(sent_in(r, n, k, pn));
        }
    }
}

/// ... and stand with it.
proof fn lemma_stands_front(h: Seq<Ev>, a: Seq<Act>, o: LdRun, r: LdRun, m: Map<quic::datagram::PathId, crate::theorem::Addr>, x: crate::theorem::Addr)
    requires
        stands(h, a, r, o.steps.len() as int, m, 0, x),
        r.grew(o),
    ensures
        stands(h, a, o, o.steps.len() as int, m, 0, x),
        o.now_state() == r.at(o.steps.len() as int),
        ld_ok(o) && homed(o, 0) && unreset(o),
{
    let n = o.steps.len() as int;
    lemma_slot_zero();
    assert(o.now_state() == r.at(n) && r.steps.take(n) =~= o.steps && o.steps.take(n) =~= o.steps) by {
        reveal(LdRun::grew);
    }
    reveal(stands);
    lemma_agrees_front(a, o, r);
    lemma_before_kept(r, o, 0);
    assert(unreset(o)) by {
        reveal(unreset);
        lemma_grew_refl(o);
        lemma_steps_kept(o, o, r);
    }
}

/// The history around the ending packet, the log's entry `kc`: up to it, and after the first of its frames that were done.
#[verifier::spinoff_prover]
proof fn lemma_around(g: Rx, r: LdRun, log: Seq<TlsCall>, jc: int, kc: int) -> (res: (LdRun, LdRun, int))
    requires
        g.rx_runs(),
        g.log == log.take(jc) && g.m.steps.len() == g.o,
        cut_at(g.m, r, log, g.n0, g.now, jc, g.r),
        g.n0 <= kc < log.len(),
        log[kc] is Got,
        none_got(log, kc + 1),
    ensures
        ({
            let (r0, r1, f) = res;
            let p = log[kc]->Got_p;
            &&& kc <= jc
            &&& g.cut(kc, r0) && g.r.grew(r0)
            &&& 0 <= f <= p.frames.len()
            &&& ld_frames(r0, r1, of_kind(p.kind, p.frames.take(f)), g.now, ack_tp_in(log.take(kc).take(log[kc]->Got_seen as int)))
            &&& ld_idle(r1, r)
        }),
{
    let (z, lg) = (g.r, g.log);
    let p = log[kc]->Got_p;
    let xs = of_kind(p.kind, p.frames);
    let tp = ack_tp_in(log.take(kc).take(log[kc]->Got_seen as int));
    assert(kc <= jc) by {
        if jc < kc {
            assert(!(log[kc] is Got));
        }
    }
    lemma_grew_refl(z);
    assert(lg.take(jc) =~= lg);
    assert(g.cut(jc, z)) by {
        assert(z.grew(g.m)) by {
            reveal(Rx::rx_runs);
        }
        assert(led_from(z, z.steps.len() as int));
        reveal(Rx::cut);
    }
    if jc == kc {
        assert(ld_upto(z, r, xs, g.now, tp));
        let f = choose|f: int| 0 <= f <= xs.len() && ld_frames(z, r, #[trigger] xs.take(f), g.now, tp);
        assert(0 <= f <= xs.len() && ld_frames(z, r, xs.take(f), g.now, tp)) by {
            reveal(ld_upto);
        }
        assert(xs.take(f) =~= of_kind(p.kind, p.frames.take(f)));
        lemma_idle_refl(r);
        (z, r, f)
    } else {
        assert(jc == log.len()) by {
            if jc < log.len() {
                assert(log[jc] is Got);
            }
        }
        assert(lg =~= log);
        let (r0, r1) = lemma_cut_back(g, jc, z, kc);
        assert(g.r.grew(r0)) by {
            reveal(Rx::cut);
        }
        lemma_idle_cat(r1, z, r);
        let f = p.frames.len() as int;
        assert(p.frames.take(f) =~= p.frames);
        (r0, r1, f)
    }
}

/// The unit's act `n` stands right after those woven before it.
#[verifier::spinoff_prover]
proof fn lemma_next_put(r: LdRun, addrs: Map<quic::datagram::PathId, crate::theorem::Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n < xs.len(),
        0 <= o <= r.steps.len(),
        !is_rec(xs[n]),
        forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent),
    ensures
        after_first(woven(r, addrs, false, o, b, xs), weave(r, addrs, false, o, b, xs, n), moved(weave(r, addrs, false, o, b, xs, n), xs[n])),
{
    let (a, f1) = (weave(r, addrs, false, o, b, xs, n), woven(r, addrs, false, o, b, xs));
    let y = moved(a, xs[n]);
    let one = weave(r, addrs, false, o, b, xs, n + 1);
    assert(put(a, xs[n]) == a.push(y));
    assert(one.len() > a.len() && one.take(a.len() as int + 1) =~= a.push(y));
    crate::fits_run::lemma_weave_first(r, addrs, false, o, b, xs, n + 1);
    assert(f1.take(one.len() as int) == one);
    assert(f1.take(a.len() as int + 1) =~= one.take(a.len() as int + 1));
    crate::fits_run::lemma_weave_upto(r, addrs, false, o, b, xs, 0, n);
    assert(b.len() <= weave(r, addrs, false, o, b, xs, 0).len());
    lemma_woven_unsent(r, addrs, o, b, xs);
    reveal(after_first);
}

/// Where the acts stand at entry `kc`, and that the whole life has them first and then the packet's act.
#[verifier::spinoff_prover]
proof fn lemma_laid_at(g: Rx, r0: LdRun, kc: int, xs: Seq<Act>) -> (a: Seq<Act>)
    requires
        g.rx_runs(),
        g.begun(),
        g.cut(kc, r0),
        g.r.grew(r0),
        g.p == 0,
        g.b.len() > 0,
        g.all().is_prefix_of(xs),
        g.xs(kc).len() < xs.len(),
        g.xs(kc).len() <= g.all().len(),
        forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent),
        !is_rec(xs[g.xs(kc).len() as int]),
    ensures
        ({
            let (n, f1) = (g.xs(kc).len() as int, woven(g.r, g.addrs, false, g.o, g.b, xs));
            &&& after_first(f1, a, moved(a, xs[n]))
            &&& strip(a) == strip(g.b) + strip(xs.take(n))
            &&& stands(g.h, a, r0, r0.steps.len() as int, g.addrs, 0, g.x)
            &&& slot_addr(g.addrs, 0) == g.x
            &&& sync(g.h, g.cfg, g.l, a, r0.now_state(), 0, g.x)
            &&& ld_ok(r0) && homed(r0, 0) && unreset(r0)
            &&& homebody(g.h, a, g.x) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& r0.now_state().clock == g.r.at(g.o).clock
            &&& time_of(g.h, a) == g.time()
            &&& tls(g.h, g.cfg, g.l, a) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(kc))
        }),
{
    let (n, i) = (g.xs(kc).len() as int, r0.steps.len() as int);
    let (zs, f1) = (g.all(), woven(g.r, g.addrs, false, g.o, g.b, xs));
    let us = xs.skip(zs.len() as int);
    assert(xs =~= zs + us) by {
        assert(xs.take(zs.len() as int) =~= zs);
    }
    lemma_level(g, kc, r0);
    let a = g.laid(kc);
    lemma_rx_weave_first(g.r, g.addrs, g.o, g.b, zs, us, n);
    assert(a == weave(g.r, g.addrs, false, g.o, g.b, xs, n));
    lemma_weave_strip(g.r, g.addrs, false, g.o, g.b, xs, n);
    assert(a.len() > 0) by {
        assert(g.b.len() <= a.len());
    }
    lemma_slot_zero();
    lemma_stands(g, kc, a, i);
    lemma_stands_front(g.h, a, r0, g.r, g.addrs, g.x);
    assert(sync(g.h, g.cfg, g.l, a, g.r.at(i), 0, g.x) && g.o <= i <= g.r.steps.len()) by {
        reveal(Rx::level);
    }
    lemma_clock_same(g, i);
    assert(homebody(g.h, a, g.x) && (a[0] is Opened || a[0] is Refused) && time_of(g.h, a) == g.time() && tls(g.h, g.cfg, g.l, a) == tls_fold(
        g.cfg.chains,
        g.l.tp,
        g.log.take(kc),
    )) by {
        reveal(Rx::plain);
    }
    assert(0 <= g.o) by {
        reveal(Rx::rx_runs);
    }
    lemma_next_put(g.r, g.addrs, g.o, g.b, xs, n);
    a
}

/// The unit `i`, a datagram, ended the connection of life `j`; entry `kc` of the log is its last packet's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_closing_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: crate::theorem::Addr, kc: int)
    -> (res: (Seq<Act>, LdRun, LdRun, int))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        units[i] is Datagram,
        cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let n = log_acts(q.log, p.log.len() as int, kc, old.hist.len() as int, draw_ix(old.hist), w.ls[j].acts.len()).len() as int;
            &&& shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
            &&& p.log.len() <= kc < q.log.len() && q.log[kc] is Got && none_got(q.log, kc + 1)
            &&& n < xs.len() && !is_rec(xs[n])
            &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
        }),
    ensures
        ({
            let (a, r0, r1, f) = res;
            let (old, new) = (run[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let (q, addrs) = (new.slots[c].q, new.slots[c].addrs);
            let b = whole_of(run, units, i)[j];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let n = log_acts(q.log, old.slots[c].q.log.len() as int, kc, old.hist.len() as int, draw_ix(old.hist), w.ls[j].acts.len()).len() as int;
            let pk = q.log[kc]->Got_p;
            let t = time_of(h, b);
            &&& after_first(whole_of(run, units, i + 1)[j], a, moved(a, xs[n]))
            &&& strip(a) == strip(b) + strip(xs.take(n))
            &&& stands(h, a, r0, r0.steps.len() as int, addrs, 0, x)
            &&& slot_addr(addrs, 0) == x
            &&& sync(h, cfg, ls[j], a, r0.now_state(), 0, x)
            &&& ld_ok(r0) && homed(r0, 0) && unreset(r0)
            &&& homebody(h, a, x) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& r0.now_state().clock <= t
            &&& time_of(h, a) == t
            &&& tls(h, cfg, ls[j], a) == tls_fold(cfg.chains, ls[j].tp, q.log.take(kc))
            &&& 0 <= f <= pk.frames.len()
            &&& ld_frames(r0, r1, of_kind(pk.kind, pk.frames.take(f)), t, ack_tp_in(q.log.take(kc).take(q.log[kc]->Got_seen as int)))
            &&& ld_idle(r1, q.h3s.conn.ld)
            &&& ld_ok(q.h3s.conn.ld) && homed(q.h3s.conn.ld, 0)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let c = leader(w2, j);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let (g, jc) = lemma_cut_facts(h, cfg, ls, run, units, i, j, x);
    let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
    lemma_front_runs(g, e, r, q.log, q.tls, jc);
    lemma_front_begun(g, e, q.log, jc);
    let (r0, r1, f) = lemma_around(g, r, q.log, jc, kc);
    assert(g.xs(kc) == log_acts(q.log, g.n0 as int, kc, g.at, g.rd, g.cnt)) by {
        lemma_front_acts(cfg.chains, ls[j].tp, q.log, g.n0 as int, kc, jc, g.at, g.rd, g.cnt);
    }
    lemma_acts_front(q.log, g.n0 as int, kc, jc, g.at, g.rd, g.cnt);
    assert(g.log.take(kc) =~= q.log.take(kc));
    let a = lemma_laid_at(g, r0, kc, xs);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cuts_shape(h, old, u, new, w, w2, whole_of(run, units, i), j);
    assert(whole_of(run, units, i + 1)[j] == woven(g.r, g.addrs, false, g.o, g.b, xs));
    assert(g.r.at(g.o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    (a, r0, r1, f)
}

} // verus!
