//! The losses that no packet opened decided (RFC 9002 §6.1.2, §6.2.4; master clause B7): a timeout found them, so by the acts so far they are
//! overtaken at the time of the last clock reading (`master::overtaken`); or a PTO expired before, and its probe needs their room.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::{lemma_mute_add, mute_act};
use crate::home_ack::{flew_as, lemma_pkt_flown};
use crate::decided::*;
use crate::master::*;
use crate::recs::{flights, recorded, tied, Flown};
use crate::ruling::*;
use crate::strip::is_rec;
use crate::settling::{lemma_rec_keep, tame};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{loss_delay_spec, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_range};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{lemma_queued_ok, queued_ok};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{lemma_queue_step, waiting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{first_lost, ld_ok, probe_owed, rfc_lost, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// A PTO came first
// =====================================================================================================================

/// A PTO expired in `a`.
pub open spec fn had_pto(a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Pto
}

/// Recovery owes a probe only if the acts have a PTO.
pub open spec fn owing(a: Seq<Act>, s: LdState) -> bool {
    probe_owed(s.v) ==> had_pto(a)
}

pub proof fn lemma_owing_more(a: Seq<Act>, ys: Seq<Act>, s: LdState)
    requires
        owing(a, s),
    ensures
        owing(a + ys, s),
{
    if had_pto(a) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Pto;
        assert((a + ys)[i] is Pto);
    }
}

pub proof fn lemma_owing_step(a: Seq<Act>, r: LdRun, i: int, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        owing(a, r.at(i)),
    ensures
        owing(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs), r.at(i + 1)),
{
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs);
    if r.steps[i].act is Pto {
        quic::api_spec::ld_thm::lemma_at(r, i);
        assert((a + ys)[a.len() as int] is Pto);
    } else {
        if probe_owed(r.at(i + 1).v) {
            lemma_owed(r, i);
        }
        lemma_owing_more(a, ys, r.at(i));
    }
}

pub proof fn lemma_owing_run(a: Seq<Act>, r: LdRun, i: int, j: int, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        owing(a, r.at(i)),
    ensures
        owing(a + run_acts(r, addrs, i, j), r.at(j)),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, addrs, i, j) =~= a);
    } else {
        lemma_owing_run(a, r, i, j - 1, addrs);
        let ys = run_acts(r, addrs, i, j - 1);
        lemma_owing_step(a + ys, r, j - 1, addrs);
        assert(a + run_acts(r, addrs, i, j) =~= a + ys + step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs));
    }
}

// =====================================================================================================================
// A loss of no packet's
// =====================================================================================================================

/// Packet `pn` of `k`, a space in use, undecided by the last packet opened, may be declared lost after `a`, by the round trip to `at`.
#[verifier::opaque]
pub open spec fn slack(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    !discarded(h, cfg, l, a, k) && (had_pto(a) || forall|j: int| #[trigger] known(h, a, k, pn, j) ==> overtaken(
        pkts(h, a)[j],
        top_named(frames_in(h, a), k),
        time_of(h, a),
        loss_delay_spec(rtt(h, cfg, l, a, at)),
    ))
}

/// What acts of recovery leave alone.
pub proof fn lemma_rec_idle(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        pkts(h, a + ys) == pkts(h, a),
        flights(h, a + ys) == flights(h, a),
        time_of(h, a + ys) == time_of(h, a),
        frames_in(h, a + ys) == frames_in(h, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rec_idle(h, a, zs);
        assert(is_rec(ys[ys.len() - 1]));
        assert((a + ys).drop_last() =~= a + zs);
        assert(pkts(h, a + ys) =~= pkts(h, a + zs));
        assert(flights(h, a + ys) =~= flights(h, a + zs));
        assert(frames_in(h, a + ys) =~= frames_in(h, a + zs));
    }
}

pub open spec fn slack_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Lost { k, pn } && slack(h, cfg, l, at, a, k, pn)
}

/// Packets lost together, each so.
pub proof fn lemma_rulings_lose(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, ys: Seq<Act>)
    requires
        rulings(h, cfg, l, at, a),
        forall|i: int| 0 <= i < ys.len() ==> slack_act(h, cfg, l, at, a, #[trigger] ys[i]),
    ensures
        rulings(h, cfg, l, at, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies slack_act(h, cfg, l, at, a, #[trigger] zs[i]) && is_rec(zs[i]) && mute_act(zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rulings_lose(h, cfg, l, at, a, zs);
        let y = ys[ys.len() - 1];
        assert(slack_act(h, cfg, l, at, a, y));
        lemma_rec_idle(h, a, zs);
        lemma_mute_add(h, cfg, l, a, zs, at);
        let (k, pn) = (y->Lost_k, y->Lost_pn);
        assert(slack(h, cfg, l, at, a + zs, k, pn)) by {
            reveal(slack);
            lemma_rec_keep(h, cfg, l, a, zs, k);
            if had_pto(a) {
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Pto;
                assert((a + zs)[i] is Pto);
            } else {
                assert forall|j: int| #[trigger] known(h, a + zs, k, pn, j) implies overtaken(
                    pkts(h, a + zs)[j],
                    top_named(frames_in(h, a + zs), k),
                    time_of(h, a + zs),
                    loss_delay_spec(rtt(h, cfg, l, a + zs, at)),
                ) by {
                    assert(known(h, a, k, pn, j));
                }
            }
        }
        assert(a + ys =~= (a + zs).push(y));
        lemma_rulings_push(h, cfg, l, at, a + zs, y);
    }
}

/// What the controller takes, of spaces in use.
pub proof fn lemma_rulings_take(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, ys: Seq<Act>)
    requires
        rulings(h, cfg, l, at, a),
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]) && !(ys[i] is Acked) && !(ys[i] is Lost) && (ys[i] matches Act::Counted { k, .. }
            ==> !discarded(h, cfg, l, a, k)),
    ensures
        rulings(h, cfg, l, at, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) && !(zs[i] is Acked) && !(zs[i] is Lost) && (zs[i] matches Act::Counted {
            k,
            ..
        } ==> !discarded(h, cfg, l, a, k)) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rulings_take(h, cfg, l, at, a, zs);
        let y = ys[ys.len() - 1];
        assert(is_rec(y));
        if let Act::Counted { k, .. } = y {
            lemma_rec_keep(h, cfg, l, a, zs, k);
            reveal(held);
        }
        assert(a + ys =~= (a + zs).push(y));
        lemma_rulings_push(h, cfg, l, at, a + zs, y);
    }
}

/// The packet that waits first is of a space in use.
pub open spec fn front_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState) -> bool {
    s.v.backlog.len() > 0 && s.v.backlog[0].gen == s.v.space_gen[s.v.backlog[0].space as int] ==> !discarded(h, cfg, l, a, space_kind(s.v.backlog[0].space))
}

/// ... as recovery gave up the spaces that the acts discarded, and what waits was sent before.
#[verifier::spinoff_prover]
proof fn lemma_front_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int)
    requires
        ld_ok(r),
        0 <= v < r.steps.len(),
        r.steps[v].act is Pump,
        r.at(v).v.teardown == 0,
        given_too(h, cfg, l, a, r.at(v)),
    ensures
        front_live(h, cfg, l, a, r.at(v)),
{
    let s = r.at(v);
    if s.v.backlog.len() > 0 {
        lemma_queued_ok(r, v);
        quic::api_spec::ld_thm::lemma_at(r, v);
        quic::api_spec::ld_fate::lemma_fit(r, v);
        let (t, act) = (r.at(v + 1), r.steps[v].act);
        lemma_queue_step(s, act, t);
        let w = waiting(s.v.backlog);
        let ps = quic::api_spec::ld_fold::takes(s, act);
        assert(w + quic::api_spec::ld_fold::detects(s, act) =~= w);
        assert((ps + waiting(t.v.backlog))[0] == ps[0]);
        assert(w.len() > 0 && w[0].space == s.v.backlog[0].space && w[0].gen == s.v.backlog[0].gen);
        reveal(queued_ok);
        assert(sp(space_kind(w[0].space)) == w[0].space);
        reveal(given_too);
    }
}

// =====================================================================================================================
// The packets in flight, and when they left
// =====================================================================================================================

/// The packets of `a` left when `s`'s records of space `k` say.
pub open spec fn aged(h: Seq<Ev>, a: Seq<Act>, s: LdState, k: PacketKind) -> bool {
    forall|y: int, j: int| 0 <= y < s.fl[sp(k)].len() && #[trigger] known(h, a, k, s.fl[sp(k)][y].pn, j) ==> pkts(h, a)[j].time == s.fl[sp(k)][y].time
}

/// The spaces that `a` discarded, `s` gave up.
#[verifier::opaque]
pub open spec fn given_too(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState) -> bool {
    forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) ==> given_up(s, k)
}

/// Neither recovery's acts, nor a datagram sent, nor what HTTP/3 reads and answers discards a space.
pub proof fn lemma_given_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState)
    requires
        given_too(h, cfg, l, a, s),
        forall|i: int| 0 <= i < ys.len() ==> tame(#[trigger] ys[i]),
    ensures
        given_too(h, cfg, l, a + ys, s),
{
    reveal(given_too);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a + ys, k) implies given_up(s, k) by {
        if !discarded(h, cfg, l, a, k) {
            lemma_rec_keep(h, cfg, l, a, ys, k);
        }
    }
}

pub proof fn lemma_given_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        given_too(h, cfg, l, a, r.at(i)),
    ensures
        given_too(h, cfg, l, a, r.at(j)),
{
    reveal(given_too);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) implies given_up(r.at(j), k) by {
        lemma_gone_range(r, i, j, k);
    }
}

/// `act`, from `s`, may be what the acts `a` lose next: it is no later than their time, dates the packets as they do, and is of a space in use.
pub open spec fn in_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, act: LdAct) -> bool {
    match act {
        LdAct::Lost { k, now, .. } => now <= time_of(h, a) && aged(h, a, s, k) && (s.fl[sp(k)].len() > 0 ==> !discarded(h, cfg, l, a, k)),
        LdAct::Evicted { k } => s.fl[sp(k)].len() > 0 ==> !discarded(h, cfg, l, a, k),
        LdAct::Pump { .. } => s.v.teardown == 0 ==> front_live(h, cfg, l, a, s),
        _ => true,
    }
}

/// So are steps `i` to `j` of `r`.
#[verifier::opaque]
pub open spec fn timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int) -> bool {
    forall|v: int| i <= v < j ==> in_time(h, cfg, l, a, r.at(v), (#[trigger] r.steps[v]).act)
}

pub proof fn lemma_timely_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int)
    requires
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Lost) && !(r.steps[v].act is Evicted) && !(r.steps[v].act is Pump),
    ensures
        timely(h, cfg, l, a, r, i, j),
{
    reveal(timely);
}

pub proof fn lemma_timely_part(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, j: int, i2: int, j2: int)
    requires
        timely(h, cfg, l, a, r, i, j),
        i <= i2 && j2 <= j,
        forall|m: int| 0 <= m < ys.len() ==> is_rec(#[trigger] ys[m]),
    ensures
        timely(h, cfg, l, a + ys, r, i2, j2),
{
    reveal(timely);
    lemma_rec_idle(h, a, ys);
    assert forall|v: int| i2 <= v < j2 implies in_time(h, cfg, l, a + ys, r.at(v), (#[trigger] r.steps[v]).act) by {
        let (s, act) = (r.at(v), r.steps[v].act);
        assert(in_time(h, cfg, l, a, s, act));
        if act is Pump && s.v.teardown == 0 && s.v.backlog.len() > 0 && s.v.backlog[0].gen == s.v.space_gen[s.v.backlog[0].space as int] {
            lemma_rec_keep(h, cfg, l, a, ys, space_kind(s.v.backlog[0].space));
        }
        if act is Lost || act is Evicted {
            let k = if act is Lost { act->Lost_k } else { act->Evicted_k };
            if s.fl[sp(k)].len() > 0 {
                lemma_rec_keep(h, cfg, l, a, ys, k);
            }
            if act is Lost {
                assert forall|y: int, z: int| 0 <= y < s.fl[sp(k)].len() && #[trigger] known(h, a + ys, k, s.fl[sp(k)][y].pn, z)
                    implies pkts(h, a + ys)[z].time == s.fl[sp(k)][y].time by {
                    assert(known(h, a, k, s.fl[sp(k)][y].pn, z));
                }
            }
        }
    }
}

/// From what the connection's history has of the packets in flight `fs`, `a`'s the first of them.
#[verifier::spinoff_prover]
pub proof fn lemma_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, fs: Seq<Flown>, addrs: Map<PathId, Addr>, t: u64)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        tied(sents(r.steps), fs, addrs),
        flights(h, a).is_prefix_of(fs),
        t <= time_of(h, a),
        given_too(h, cfg, l, a, r.at(i)),
        forall|v: int| i <= v < j ==> ((#[trigger] r.steps[v]).act matches LdAct::Lost { now, .. } ==> now <= t),
    ensures
        timely(h, cfg, l, a, r, i, j),
{
    reveal(timely);
    let ss = sents(r.steps);
    assert forall|v: int| i <= v < j implies in_time(h, cfg, l, a, r.at(v), (#[trigger] r.steps[v]).act) by {
        let act = r.steps[v].act;
        if act is Pump && r.at(v).v.teardown == 0 {
            lemma_given_on(h, cfg, l, a, r, i, v);
            lemma_front_live(h, cfg, l, a, r, v);
        }
        if act is Lost || act is Evicted {
            let k = if act is Lost { act->Lost_k } else { act->Evicted_k };
            let fl = r.at(v).fl[sp(k)];
            if fl.len() > 0 {
                lemma_flight_live(r, v, k);
                lemma_given_on(h, cfg, l, a, r, i, v);
                reveal(given_too);
            }
            if act is Lost {
                assert forall|y: int, z: int| 0 <= y < fl.len() && #[trigger] known(h, a, k, fl[y].pn, z) implies pkts(h, a)[z].time == fl[y].time by {
                    let n = quic::api_spec::ld_rtt::lemma_aloft_sent(r, v, k, y);
                    let m = lemma_pkt_flown(h, a, z);
                    reveal(tied);
                    assert(flights(h, a)[m] == fs[m]);
                    assert(recorded(ss[m], fs[m], addrs));
                    lemma_sent_apart(r, n, m);
                }
            }
        }
    }
}

/// The step `v`, a loss that a timeout found or a packet given up for a probe: its acts may come.
#[verifier::spinoff_prover]
pub proof fn lemma_lost_slack(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, addrs: Map<PathId, Addr>, z: PathId, x: Addr)
    requires
        ld_ok(r),
        0 <= v < r.steps.len(),
        r.steps[v].act is Lost || r.steps[v].act is Evicted,
        timely(h, cfg, l, a, r, v, v + 1),
        owing(a, r.at(v)),
        r.at(v).v.rtt.dom() == set![z],
        r.at(v).v.rtt[z] == rtt(h, cfg, l, a, x),
        forall|k: PacketKind| #[trigger] r.at(v).la[sp(k)] == top_named(frames_in(h, a), k),
    ensures
        ({
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            forall|m: int| 0 <= m < ys.len() ==> slack_act(h, cfg, l, x, a, #[trigger] ys[m])
        }),
{
    quic::api_spec::ld_thm::lemma_at(r, v);
    let (s, act) = (r.at(v), r.steps[v].act);
    let ys = step_acts(s, act, r.steps[v].to, addrs);
    reveal(slack);
    assert(in_time(h, cfg, l, a, s, act)) by {
        reveal(timely);
    }
    if let LdAct::Lost { k, now, q, n } = act {
        assert(s.v.rtt.dom().contains(q));
        assert(q == z);
        assert forall|m: int| 0 <= m < ys.len() implies slack_act(h, cfg, l, x, a, #[trigger] ys[m]) by {
            let f = s.fl[sp(k)][m];
            assert(rfc_lost(f, s.la[sp(k)]->0, now, loss_delay_spec(s.v.rtt[q])));
            assert forall|j: int| #[trigger] known(h, a, k, f.pn, j) implies overtaken(
                pkts(h, a)[j],
                top_named(frames_in(h, a), k),
                time_of(h, a),
                loss_delay_spec(rtt(h, cfg, l, a, x)),
            ) by {}
        }
    }
}

} // verus!
