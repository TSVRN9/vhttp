//! The round trip after a datagram that ended its connection, over all the packets loss recovery took of it: `home_log`'s argument for the
//! steps of an ended call, whose history is what the entries say and no more. The acts then have loss recovery's round trip (RFC 9002
//! §5.3), however many of the datagram's packets carried an ACK.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::h3_told::is_said;
use crate::heard_step::act_of;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::*;
use crate::theorem::*;
use crate::ruling::*;
use crate::late::*;
use crate::probe_owed::{made_at, made_for, spare};
use crate::home_wait::*;
use crate::home_near::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;
use crate::home_run::*;
use crate::gone_tls::{lemma_mild_rtt, mild, mild_frames, mild_from, same_est};
use crate::home_ack::lemma_run_idle;
use crate::gone_lone::lemma_put_len;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_idle_grew;

verus! {

/// From the slot `s` before the datagram, whose acts are `a`: loss recovery took the entries of `log` since to `z`, and the acts of those
/// entries, `xs`, then have its round trip.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_sync(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, xs: Seq<Act>, log: Seq<TlsCall>, z: LdRun,
    said: tls::api_spec::SpecTls, t: u64, x: Addr, at: int, rd: int, cnt: nat)
    requires
        home_slot(h, cfg, l, s, a, t, x),
        s.q.h3s.conn.now <= t && s.q.h3s.conn.ld.now_state().clock <= t,
        log_ran(s.q.h3s.conn.ld, z, log, s.q.log.len(), clamped(t, s.q.h3s.conn.now)),
        ld_ok(z),
        homed(z, 0),
        s.q.log.len() <= log.len(),
        log.take(s.q.log.len() as int) == s.q.log,
        sents(s.q.h3s.conn.ld.steps).len() == flights(h, a).len(),
        all_judged(h, a),
        agrees(a, s.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int),
        tied(sents(s.q.h3s.conn.ld.steps), flights(h, a), s.addrs),
        sents(z.steps) == sents(s.q.h3s.conn.ld.steps),
        apart_all(pkts(h, a)),
        homebody(h, a, x),
        homebody(h, xs, x),
        flights(h, xs).len() == 0,
        given_too(h, cfg, l, a, s.q.h3s.conn.ld.now_state()),
        tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, s.q.log),
        acts_ok(cfg.chains, l.tp, log),
        ran_ok(log, said),
        said.cfg == cfg.chains && said.tp == l.tp,
        forall|k: int| s.q.log.len() <= k < log.len() && (#[trigger] log[k]) is Fed ==> log[k]->Fed_rand == tls_rand(h, rd),
        xs == log_acts(log, s.q.log.len() as int, log.len() as int, at, rd, cnt),
    ensures
        z.now_state().v.rtt[0] == rtt(h, cfg, l, woven(z, s.addrs, false, s.q.h3s.conn.ld.steps.len() as int, a, xs), x),
{
    hide(tls::server::spec_on_crypto);
    let (e, p) = (s.q.h3s.conn.ld, s.q);
    let now = clamped(t, p.h3s.conn.now);
    let o = e.steps.len() as int;
    let n0 = p.log.len() as int;
    let g = Rx { h, cfg, l, r: z, addrs: s.addrs, p: 0, x, o, b: a, m: e, log, n0: p.log.len(), at, rd, cnt, now };
    assert(unreset(e) && a.len() > 0 && one_addr(s.addrs, 0, x) && sync(h, cfg, l, a, e.now_state(), 0, x) && (a[0] is Opened || a[0] is Refused)
        && time_of(h, a) == t) by {
        reveal(home_slot);
    }
    assert forall|k: int| n0 <= k < log.len() && (#[trigger] log[k]) is Got implies no_reply(log[k]->Got_p.frames) by {
        lemma_heard_home(h, log, n0, at, rd, cnt, x, k);
    }
    lemma_ran_unreset(e, z, log, p.log.len(), now);
    lemma_grew_refl(e);
    lemma_slot_zero();
    assert(g.rx_runs()) by {
        lemma_runs_tls(g, said);
        assert(ld_ok(g.r));
        assert(homed(g.r, g.z()));
        assert(unreset(g.r));
        assert(one_addr(g.addrs, g.p, g.x));
        assert(g.o == g.m.steps.len() && g.m.steps.len() <= g.r.steps.len()) by {
            reveal(LdRun::grew);
        }
        assert(g.r.grew(g.m));
        quic::api_spec::ld_late::lemma_lossless_none(g.m, g.o);
        assert(g.n0 <= g.log.len());
        assert(g.all() == xs);
        assert(homebody(g.h, g.all(), g.x));
        reveal(Rx::rx_runs);
    }
    assert(g.begun()) by {
        assert(z.at(o) == e.now_state() && z.steps.take(o) =~= e.steps) by {
            reveal(LdRun::grew);
        }
        lemma_agrees_grew(a, e, z);
        reveal(Rx::begun);
    }
    lemma_unit_level(g);
    assert(g.all() == xs);
    let w = woven(z, s.addrs, false, o, a, xs);
    assert(g.z() == 0);
    assert(sync(h, cfg, l, w, z.now_state(), 0, x));
    reveal(sync);
}

/// Recovery steps to the history from `o` to `n` begin with an ACK frame's.
spec fn led_on(o: LdRun, n: LdRun) -> bool {
    n.grew(o) && led_from(n, o.steps.len() as int)
}

/// ... as those of an ended call's entries do.
#[verifier::spinoff_prover]
pub proof fn lemma_ran_led(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_reply(b[k]->Got_p.frames),
    ensures
        n.grew(o),
        led_from(n, o.steps.len() as int),
        sents(n.steps) == sents(o.steps),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_grew(o, n);
        lemma_idle_mute(o, n, now);
        reveal(ld_idle);
    } else {
        let t = b.drop_last();
        let d = choose|d: LdRun| log_ran(o, d, t, i, now) && #[trigger] entry_ran(d, n, t, b.last(), now);
        assert forall|k: int| i <= k < t.len() && (#[trigger] t[k]) is Got implies no_reply(t[k]->Got_p.frames) by {
            assert(t[k] == b[k]);
        }
        lemma_ran_led(o, d, t, i, now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                assert(b[b.len() - 1] is Got);
                let xs = of_kind(p.kind, p.frames);
                assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]).1 is PathResponse) by {
                    assert(xs[v].1 == p.frames[v]);
                    assert(!(p.frames[v] is PathResponse));
                }
                lemma_frames_led(d, n, xs, now, ack_tp_in(t.take(seen as int)));
                crate::gone_took::lemma_frames_mute(d, n, xs, now, ack_tp_in(t.take(seen as int)));
                lemma_led_on(o, d, n);
            },
            _ => {
                lemma_idle_grew(d, n);
                lemma_idle_mute(d, n, now);
                assert(led_from(n, d.steps.len() as int)) by {
                    reveal(ld_idle);
                }
                lemma_led_on(o, d, n);
            },
        }
    }
}

proof fn lemma_idle_mute(o: LdRun, n: LdRun, now: u64)
    requires
        ld_idle(o, n),
    ensures
        sents(n.steps) == sents(o.steps),
{
    let (none, tp) = (Seq::<(PacketKind, SpecFrame)>::empty(), ack_tp_in(Seq::<TlsCall>::empty()));
    lemma_idle_refl(o);
    lemma_frames_nil(o, o, none, now, tp);
    lemma_frames_idle(o, o, n, none, now, tp);
    crate::gone_took::lemma_frames_mute(o, n, none, now, tp);
}

proof fn lemma_led_on(o: LdRun, d: LdRun, n: LdRun)
    requires
        d.grew(o),
        n.grew(d),
        led_from(d, o.steps.len() as int),
        led_from(n, d.steps.len() as int),
    ensures
        n.grew(o),
        led_from(n, o.steps.len() as int),
{
    lemma_grew_trans(o, d, n);
    reveal(LdRun::grew);
    let (i, j) = (o.steps.len() as int, d.steps.len() as int);
    assert forall|q: int| i <= q < n.steps.len() && !no_frames((#[trigger] n.steps[q]).act) implies exists|v: int|
        i <= v <= q && (#[trigger] n.steps[v]).act is Named by {
        if q < j {
            assert(n.steps[q] == d.steps[q]);
            let v = choose|v: int| i <= v <= q && (#[trigger] d.steps[v]).act is Named;
            assert(n.steps[v] == d.steps[v]);
        }
    }
}

/// The first ACK frame's step from `i` on.
proof fn lemma_first_mark(s: Seq<LdStep>, i: int, v: int)
    requires
        0 <= i <= v < s.len(),
        s[v].act is Named,
    ensures
        nth_mark(s, false, i, 0) <= v,
    decreases v - i,
{
    if !(s[i].act is Named) {
        lemma_first_mark(s, i + 1, v);
    }
}

/// Before it no frame did anything, so recovery has no act of its own there.
pub proof fn lemma_quiet_before(r: LdRun, addrs: Map<PathId, Addr>, o: int)
    requires
        0 <= o <= r.steps.len(),
        led_from(r, o),
    ensures
        run_acts(r, addrs, o, nth_mark(r.steps, false, o, 0)) == Seq::<Act>::empty(),
        o <= nth_mark(r.steps, false, o, 0) <= r.steps.len(),
{
    let m = nth_mark(r.steps, false, o, 0);
    lemma_mark_range(r.steps, o, 0);
    assert forall|v: int| o <= v < m implies no_frames((#[trigger] r.steps[v]).act) by {
        if !no_frames(r.steps[v].act) {
            let n = choose|n: int| o <= n <= v && (#[trigger] r.steps[n]).act is Named;
            lemma_first_mark(r.steps, o, n);
        }
    }
    lemma_run_idle(r, addrs, o, m);
}

proof fn lemma_mark_range(s: Seq<LdStep>, i: int, c: nat)
    requires
        0 <= i <= s.len(),
    ensures
        i <= nth_mark(s, false, i, c) <= s.len(),
    decreases s.len() - i,
{
    if i < s.len() {
        if !(s[i].act is Named) {
            lemma_mark_range(s, i + 1, c);
        } else if c != 0 {
            lemma_mark_range(s, i + 1, (c - 1) as nat);
        }
    }
}

/// The acts woven of a call whose first ACK frame is in its packet `xs[t]` or later: up to that packet they are the call's own, and after
/// it only its packets and recovery's, none of which says anything of the round trip if the later packets do not.
#[verifier::spinoff_prover]
pub proof fn lemma_woven_upto(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, t: int, i: int)
    requires
        0 <= o <= r.steps.len(),
        led_from(r, o),
        b.len() > 0,
        0 <= t < xs.len(),
        0 <= i <= xs.len(),
        marks_in(xs, false, t) == 0,
        forall|v: int| 0 <= v < xs.len() ==> !is_rec(#[trigger] xs[v]),
        forall|v: int| t < v < xs.len() ==> mild(#[trigger] xs[v]),
    ensures
        ({
            let w = weave(r, addrs, false, o, b, xs, i);
            &&& i <= t ==> w == put_all(b, xs.take(i))
            &&& i > t ==> w.len() >= b.len() + t + 1 && w.take(b.len() + t + 1) == put_all(b, xs.take(t + 1)) && forall|v: int|
                b.len() + t + 1 <= v < w.len() ==> mild(#[trigger] w[v])
        }),
    decreases i,
{
    let m = nth_mark(r.steps, false, o, 0);
    lemma_quiet_before(r, addrs, o);
    if i == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(b + Seq::<Act>::empty() =~= b);
    } else {
        lemma_woven_upto(r, addrs, o, b, xs, t, i - 1);
        let w = weave(r, addrs, false, o, b, xs, i - 1);
        let y = xs[i - 1];
        let ys = run_acts(r, addrs, stop(r, false, o, xs, i - 1), stop(r, false, o, xs, i));
        lemma_steps_rec(r, addrs, stop(r, false, o, xs, i - 1), stop(r, false, o, xs, i));
        lemma_put_len(b, xs.take(i - 1));
        assert(xs.take(i).drop_last() =~= xs.take(i - 1));
        assert(put_all(b, xs.take(i)) == put(put_all(b, xs.take(i - 1)), y));
        assert(put(w, y) == w.push(moved(w, y)));
        assert(weave(r, addrs, false, o, b, xs, i) == join(put(w, y), ys));
        assert(join(put(w, y), ys) == w.push(moved(w, y)) + ys);
        if i <= t {
            lemma_marks_upto(xs, t, i - 1);
            lemma_marks_upto(xs, t, i);
            assert(stop(r, false, o, xs, i - 1) == m && stop(r, false, o, xs, i) == m);
            assert(ys =~= Seq::<Act>::empty());
            assert(w.push(moved(w, y)) + ys =~= w.push(moved(w, y)));
        } else if i == t + 1 {
            lemma_put_len(b, xs.take(i));
            assert((w.push(moved(w, y)) + ys).take(b.len() + t + 1) =~= w.push(moved(w, y)));
            let z = w.push(moved(w, y)) + ys;
            assert forall|v: int| b.len() + t + 1 <= v < z.len() implies mild(#[trigger] z[v]) by {
                assert(z[v] == ys[v - w.len() - 1]);
                assert(is_rec(ys[v - w.len() - 1]));
            }
        } else {
            let z = w.push(moved(w, y)) + ys;
            assert(z.take(b.len() + t + 1) =~= w.take(b.len() + t + 1));
            assert(mild(y));
            assert forall|v: int| b.len() + t + 1 <= v < z.len() implies mild(#[trigger] z[v]) by {
                if v < w.len() {
                    assert(z[v] == w[v]);
                } else if v > w.len() {
                    assert(z[v] == ys[v - w.len() - 1]);
                    assert(is_rec(ys[v - w.len() - 1]));
                }
            }
        }
    }
}

proof fn lemma_marks_upto(xs: Seq<Act>, t: int, i: int)
    requires
        0 <= i <= t,
        marks_in(xs, false, t) == 0,
    ensures
        marks_in(xs, false, i) == 0,
    decreases t - i,
{
    if i < t {
        lemma_marks_upto(xs, t, i + 1);
    }
}

/// The acts of `b` then `ys`, none of recovery's, as far as the first `i` of `ys`.
proof fn lemma_put_take(b: Seq<Act>, ys: Seq<Act>, i: int)
    requires
        0 <= i <= ys.len(),
        forall|v: int| 0 <= v < ys.len() ==> !is_rec(#[trigger] ys[v]),
    ensures
        put_all(b, ys).take(b.len() + i) == put_all(b, ys.take(i)),
    decreases ys.len(),
{
    lemma_put_len(b, ys);
    if i == ys.len() {
        assert(ys.take(i) =~= ys);
        assert(put_all(b, ys).take(b.len() + i) =~= put_all(b, ys));
    } else {
        let t = ys.drop_last();
        lemma_put_take(b, t, i);
        lemma_put_len(b, t);
        assert(t.take(i) =~= ys.take(i));
        assert(ys.last() == ys[ys.len() - 1]);
        assert(put_all(b, ys) == put(put_all(b, t), ys.last()));
        assert(put_all(b, ys).take(b.len() + i) =~= put_all(b, t).take(b.len() + i));
    }
}

/// Where the call's packets but `xs[t]` say nothing of the round trip, the acts before and the call's own have the round trip of the acts
/// woven with recovery's: the later of those come after `xs[t]` and say nothing of it either.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, ys: Seq<Act>,
    t: int, e: int, x: Addr)
    requires
        0 <= o <= r.steps.len(),
        led_from(r, o),
        b.len() > 0,
        0 <= t < xs.len() <= ys.len(),
        ys.take(xs.len() as int) == xs,
        forall|v: int| 0 <= v < ys.len() ==> !is_rec(#[trigger] ys[v]),
        forall|v: int| 0 <= v < xs.len() && v != t ==> mild(#[trigger] xs[v]),
        homebody(h, put_all(b, ys), x),
        homebody(h, xs, x),
        b.len() + t < e <= put_all(b, ys).len(),
        forall|w: int| b.len() + t < w < put_all(b, ys).len() ==> mild(#[trigger] put_all(b, ys)[w]),
    ensures
        same_est(rtt(h, cfg, l, woven(r, addrs, false, o, b, xs), x), rtt(h, cfg, l, put_all(b, ys).take(e), x)),
{
    let n = xs.len() as int;
    let v = b.len() + t;
    let f = put_all(b, ys);
    let w = woven(r, addrs, false, o, b, xs);
    assert forall|i: int| 0 <= i < xs.len() implies !is_rec(#[trigger] xs[i]) by {
        assert(xs[i] == ys[i]);
    }
    lemma_marks_mild(xs, t);
    lemma_woven_upto(r, addrs, o, b, xs, t, n);
    let z = weave(r, addrs, false, o, b, xs, n);
    let rest = run_acts(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int);
    lemma_steps_rec(r, addrs, stop(r, false, o, xs, n), r.steps.len() as int);
    assert(w == z + rest);
    assert(w.take(v + 1) =~= z.take(v + 1));
    assert(mild_from(w, v + 1)) by {
        assert forall|i: int| v + 1 <= i < w.len() implies mild(#[trigger] w[i]) by {
            if i < z.len() {
                assert(w[i] == z[i]);
            } else {
                assert(w[i] == rest[i - z.len()]);
                assert(is_rec(rest[i - z.len()]));
            }
        }
    }
    lemma_put_take(b, ys, t + 1);
    lemma_put_take(b, xs, t + 1);
    lemma_put_len(b, ys);
    assert(ys.take(t + 1) =~= xs.take(t + 1)) by {
        assert forall|i: int| 0 <= i < t + 1 implies ys[i] == #[trigger] xs[i] by {}
    }
    assert(z.take(v + 1) == f.take(v + 1));
    crate::home_rtt::lemma_woven_home(h, r, addrs, false, o, b, xs, x);
    assert(homebody(h, b, x)) by {
        lemma_put_len(b, ys);
        lemma_put_take(b, ys, 0);
        assert(ys.take(0) =~= Seq::<Act>::empty());
        lemma_home_take(h, b, f, x);
    }
    assert(homebody(h, w, x)) by {
        reveal(homebody);
        reveal(crate::home_full::goes_on);
        assert forall|i: int| 0 <= i < w.len() implies home_act(h, #[trigger] w[i], x) by {
            if i < b.len() {
                assert(w.take(b.len() as int)[i] == b[i]);
            }
        }
    }
    lemma_mild_rtt(h, cfg, l, w, v + 1, x);
    let g = f.take(e);
    lemma_home_take(h, g, f, x);
    assert(mild_from(g, v + 1)) by {
        assert forall|i: int| v + 1 <= i < g.len() implies mild(#[trigger] g[i]) by {
            assert(g[i] == f[i]);
        }
    }
    lemma_mild_rtt(h, cfg, l, g, v + 1, x);
    assert(g.take(v + 1) =~= f.take(v + 1));
}

proof fn lemma_marks_mild(xs: Seq<Act>, t: int)
    requires
        0 <= t <= xs.len(),
        forall|v: int| 0 <= v < t ==> mild(#[trigger] xs[v]),
    ensures
        marks_in(xs, false, t) == 0,
    decreases t,
{
    if t > 0 {
        lemma_marks_mild(xs, t - 1);
        let y = xs[t - 1];
        assert(mild(y));
        if y is Opened {
            let fs = y->Opened_p.frames;
            assert(mild_frames(fs));
            lemma_no_acks(fs);
        }
    }
}

proof fn lemma_no_acks(fs: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]) is Ack),
    ensures
        acks_of(fs) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let g = fs.drop_last();
        assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]) is Ack) by {
            assert(g[i] == fs[i]);
        }
        lemma_no_acks(g);
        assert(!(fs[fs.len() - 1] is Ack));
    }
}

/// Acts that sent nothing put no packet in flight.
pub proof fn lemma_no_flights(h: Seq<Ev>, a: Seq<Act>)
    requires
        forall|v: int| 0 <= v < a.len() ==> !((#[trigger] a[v]) is Sent),
    ensures
        flights(h, a).len() == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        let t = a.drop_last();
        assert forall|v: int| 0 <= v < t.len() implies !((#[trigger] t[v]) is Sent) by {
            assert(t[v] == a[v]);
        }
        lemma_no_flights(h, t);
        assert(!(a[a.len() - 1] is Sent));
    }
}

} // verus!
