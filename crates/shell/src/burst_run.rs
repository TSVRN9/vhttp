//! The burst limit over a run (RFC 9002 §7.7; master clause B7): the acts of a life count no more of a burst than its connection does
//! (`spent_by`), at every view and before every datagram, wherever the client is, so `home_fits::act_fits` and `paths_burst` have the limit.
//! Outside a transmit the acts only lower their count, and where the connection starts its own again there is an act that starts theirs: the packet
//! taken, the loss or the PTO of the timer, or what gave the packet number space up.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fits_run::*;
use crate::came::*;
use crate::decided::*;
use crate::exact::*;
use crate::home_ack::*;
use crate::home_end::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_tally::*;
use crate::home::*;
use crate::home_cc::*;
use crate::home_end::lemma_put_all_sent;
use crate::home_fired::lemma_heard_ran;
use crate::home_fits::*;
use crate::home_full::*;
use crate::home_room::lemma_has_rs;
use crate::home_rtt::{lemma_cfg_upto, lemma_next_pathed, lemma_same_who, tps_as};
#[cfg(verus_keep_ghost)]
use crate::pathed::{last_opened, lemma_last_opened, lemma_turned_last, lemma_turned_strip, on_road, pathed, road, turned};
use crate::home_unit::*;
use crate::home_used::lemma_some_opened;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::recs::{flights, flown, tied};
use crate::strip::{is_rec, lemma_blind_tls};
use crate::theorem::*;
use crate::woven::*;
use crate::woven::step_acts;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_step_at;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::BURST;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_range, lemma_gone_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::{renewed, sent_bytes};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_out::{owing, ran_out, runs_out};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, homely};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, ld_step};
use quic::api::ld_timer::LdEnv;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::flying;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::got_new;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::{fired_right, heard_on, timed_by};

verus! {

/// The acts `a` count no more of a burst than recovery's state `s`.
pub open spec fn spent_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState) -> bool {
    burst(h, cfg, l, a, false) <= s.v.burst_sent
}

// =====================================================================================================================
// What the acts do to their count
// =====================================================================================================================

/// The count starts again at `y`, wherever it stands.
pub open spec fn restarts(y: Act) -> bool {
    y is Opened || y is Lost || y is Pto
}

pub open spec fn some_restart(a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < a.len() && restarts(#[trigger] a[i])
}

pub open spec fn unsent(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent)
}

proof fn lemma_unsent_cat(a: Seq<Act>, b: Seq<Act>)
    requires
        unsent(a) && unsent(b),
    ensures
        unsent(a + b),
        some_restart(a) || some_restart(b) ==> some_restart(a + b),
{
    if some_restart(a) {
        let i = choose|i: int| 0 <= i < a.len() && restarts(#[trigger] a[i]);
        assert((a + b)[i] == a[i]);
    }
    if some_restart(b) {
        let i = choose|i: int| 0 <= i < b.len() && restarts(#[trigger] b[i]);
        assert((a + b)[a.len() + i] == b[i]);
    }
}

/// With no datagram the count only falls, and to nothing where it starts again.
proof fn lemma_burst_falls(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, zs: Seq<Act>)
    requires
        unsent(zs),
    ensures
        burst(h, cfg, l, b + zs, false) <= burst(h, cfg, l, b, false),
        some_restart(zs) ==> burst(h, cfg, l, b + zs, false) == 0,
    decreases zs.len(),
{
    if zs.len() == 0 {
        assert(b + zs =~= b);
    } else {
        let ys = zs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]) is Sent) by {
            assert(ys[i] == zs[i]);
        }
        lemma_burst_falls(h, cfg, l, b, ys);
        assert((b + zs).drop_last() =~= b + ys);
        assert((b + zs).last() == zs[zs.len() - 1]);
        if some_restart(zs) {
            let i = choose|i: int| 0 <= i < zs.len() && restarts(#[trigger] zs[i]);
            if i < ys.len() {
                assert(restarts(ys[i]));
            }
        }
    }
}

/// Only an act of TLS's completes the handshake.
proof fn lemma_by_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        hs_complete(h, cfg, l, a) && !hs_complete(h, cfg, l, a.drop_last()),
    ensures
        burst(h, cfg, l, a, false) == 0,
{
    assert(completes(h, cfg, l, a)) by {
        reveal(completes);
    }
}

/// ... and where that act is.
#[verifier::spinoff_prover]
proof fn lemma_burst_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, zs: Seq<Act>)
    requires
        unsent(zs),
        hs_complete(h, cfg, l, b + zs),
        !hs_complete(h, cfg, l, b),
    ensures
        burst(h, cfg, l, b + zs, false) == 0,
    decreases zs.len(),
{
    hide(burst);
    hide(hs_complete);
    let g = b + zs;
    if zs.len() == 0 {
        assert(g =~= b);
    } else {
        let ys = zs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]) is Sent) by {
            assert(ys[i] == zs[i]);
        }
        let d = b + ys;
        assert(g.drop_last() =~= d);
        if hs_complete(h, cfg, l, d) {
            lemma_burst_done(h, cfg, l, b, ys);
            let one = seq![zs[zs.len() - 1]];
            lemma_burst_falls(h, cfg, l, d, one);
            assert(d + one =~= g);
        } else {
            lemma_by_tls(h, cfg, l, g);
        }
    }
}

/// ... and where the acts give a packet number space up.
#[verifier::spinoff_prover]
proof fn lemma_burst_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, zs: Seq<Act>, k: PacketKind)
    requires
        unsent(zs),
        discarded(h, cfg, l, b + zs, k),
        !discarded(h, cfg, l, b, k),
    ensures
        burst(h, cfg, l, b + zs, false) == 0,
{
    hide(burst);
    hide(hs_complete);
    let g = b + zs;
    if k is Initial {
        let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        if i < b.len() {
            assert(b[i] == g[i]);
        }
        assert(restarts(zs[i - b.len()]));
        lemma_burst_falls(h, cfg, l, b, zs);
    } else {
        lemma_burst_done(h, cfg, l, b, zs);
    }
}

// =====================================================================================================================
// The acts of a unit that is no transmit
// =====================================================================================================================

/// Recovery's acts are no datagrams, and a packet declared lost or a PTO is one.
#[verifier::spinoff_prover]
proof fn lemma_step_restart(r: LdRun, m: Map<PathId, Addr>, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        unsent(step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)),
        runs_out(r.steps[i].act) ==> some_restart(step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.steps[i].to);
    let ys = step_acts(s, act, t, m);
    lemma_step_at(r, i);
    lemma_step_rec(s, act, t, m);
    assert forall|v: int| 0 <= v < ys.len() implies !((#[trigger] ys[v]) is Sent) by {
        assert(is_rec(ys[v]));
    }
    if runs_out(act) {
        assert(ys.len() > 0);
        assert(restarts(ys[0]));
    }
}

pub open spec fn outs(r: LdRun, i: int, j: int) -> bool {
    exists|v: int| i <= v < j && runs_out((#[trigger] r.steps[v]).act)
}

proof fn lemma_run_restart(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        unsent(run_acts(r, m, i, j)),
        outs(r, i, j) ==> some_restart(run_acts(r, m, i, j)),
    decreases j - i,
{
    if i < j {
        lemma_run_restart(r, m, i, j - 1);
        lemma_step_restart(r, m, j - 1);
        lemma_unsent_cat(run_acts(r, m, i, j - 1), step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m));
    }
}

/// One act more.
proof fn lemma_put_tail(a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, x: Act) -> (zs: Seq<Act>)
    requires
        a == b + ys,
        unsent(ys),
        !(x is Sent),
    ensures
        put(a, x) == b + zs,
        unsent(zs),
        some_restart(ys) || x is Opened ==> some_restart(zs),
{
    if is_rec(x) {
        ys
    } else {
        let one = seq![moved(a, x)];
        assert(x is Opened ==> restarts(one[0]));
        lemma_unsent_cat(ys, one);
        assert(a.push(moved(a, x)) =~= b + (ys + one));
        ys + one
    }
}

/// The steps `i` to `j` more.
proof fn lemma_join_tail(r: LdRun, m: Map<PathId, Addr>, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, i: int, j: int) -> (zs: Seq<Act>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        a == b + ys,
        unsent(ys),
    ensures
        join(a, run_acts(r, m, i, j)) == b + zs,
        unsent(zs),
        some_restart(ys) ==> some_restart(zs),
        b.len() > 0 && outs(r, i, j) ==> some_restart(zs),
{
    if a.len() == 0 {
        ys
    } else {
        lemma_run_restart(r, m, i, j);
        lemma_unsent_cat(ys, run_acts(r, m, i, j));
        assert(a + run_acts(r, m, i, j) =~= b + (ys + run_acts(r, m, i, j)));
        ys + run_acts(r, m, i, j)
    }
}

proof fn lemma_outs_cat(r: LdRun, o: int, i: int, j: int)
    requires
        o <= i <= j,
        outs(r, o, j),
    ensures
        outs(r, o, i) || outs(r, i, j),
{
    let v = choose|v: int| o <= v < j && runs_out((#[trigger] r.steps[v]).act);
    assert(v < i ==> outs(r, o, i));
}

/// `xs` woven with recovery's steps after `b`: what they add, none of it a datagram.
#[verifier::spinoff_prover]
proof fn lemma_weave_tail(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, mm: Map<PathId, Addr>, n: int) -> (zs: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, mm),
        unsent(xs),
        0 <= n <= xs.len(),
    ensures
        weave(r, m, tx, o, b, xs, n) == b + zs,
        unsent(zs),
        (exists|v: int| 0 <= v < n && (#[trigger] xs[v]) is Opened) ==> some_restart(zs),
        b.len() > 0 && outs(r, o, stop(r, tx, o, xs, n)) ==> some_restart(zs),
    decreases n,
{
    hide(outs);
    hide(some_restart);
    hide(run_acts);
    hide(stop);
    lemma_far(h, r, tx, o, b, xs, mm, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let j = stop(r, tx, o, xs, n);
    if n == 0 {
        assert(b + Seq::<Act>::empty() =~= b);
        lemma_join_tail(r, m, b, b, Seq::empty(), o, j)
    } else {
        lemma_far(h, r, tx, o, b, xs, mm, n - 1);
        let (i, a, x) = (stop(r, tx, o, xs, n - 1), weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        let ys = lemma_weave_tail(h, r, m, tx, o, b, xs, mm, n - 1);
        let us = lemma_put_tail(a, b, ys, x);
        if outs(r, o, j) {
            lemma_outs_cat(r, o, i, j);
        }
        lemma_join_tail(r, m, put(a, x), b, us, i, j)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_woven_tail(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, mm: Map<PathId, Addr>) -> (zs: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, mm),
        unsent(xs),
    ensures
        woven(r, m, tx, o, b, xs) == b + zs,
        unsent(zs),
        (exists|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Opened) ==> some_restart(zs),
        b.len() > 0 && ran_out(r, o) ==> some_restart(zs),
{
    let n = xs.len() as int;
    let ys = lemma_weave_tail(h, r, m, tx, o, b, xs, mm, n);
    lemma_far(h, r, tx, o, b, xs, mm, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let (i, e) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    let a = weave(r, m, tx, o, b, xs, n);
    let zs = lemma_join_tail(r, m, a, b, ys, i, e);
    if ran_out(r, o) {
        assert(outs(r, o, e)) by {
            reveal(ran_out);
        }
        lemma_outs_cat(r, o, i, e);
    }
    zs
}

/// A step that is no new allowance and no discard lowers no count.
#[verifier::spinoff_prover]
proof fn lemma_step_spent(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        !(act is Burst) && !(act is Discard),
    ensures
        a.v.burst_sent <= b.v.burst_sent,
{
}

proof fn lemma_steps_spent(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Burst) && !(r.steps[v].act is Discard),
    ensures
        r.at(i).v.burst_sent <= r.at(j).v.burst_sent,
    decreases j - i,
{
    if i < j {
        lemma_steps_spent(r, i, j - 1);
        lemma_step_at(r, j - 1);
        lemma_step_spent(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

/// A unit that is no transmit. Where the connection starts its count again, a packet was taken, a loss or a PTO declared, or a space given up;
/// `kept`: the timer may start it anew as it was.
#[verifier::spinoff_prover]
proof fn lemma_spent_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, mm: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, o, b, xs, mm),
        b.len() > 0,
        unsent(xs),
        spent_by(h, cfg, l, b, r.at(o)),
        keys_as(h, cfg, l, b, r.at(o)),
        keys_as(h, cfg, l, woven(r, m, tx, o, b, xs), r.now_state()),
        renewed(r, o) ==> ran_out(r, o) || r.at(o).v.burst_sent <= r.now_state().v.burst_sent || exists|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Opened,
    ensures
        spent_by(h, cfg, l, woven(r, m, tx, o, b, xs), r.now_state()),
{
    hide(discarded);
    let e = r.steps.len() as int;
    let zs = lemma_woven_tail(h, r, m, tx, o, b, xs, mm);
    assert(ld_ok(r) && 0 <= o <= e) by {
        reveal(starts_at);
    }
    lemma_burst_falls(h, cfg, l, b, zs);
    if !renewed(r, o) {
        if exists|v: int| o <= v < e && (#[trigger] r.steps[v]).act is Discard {
            let v = choose|v: int| o <= v < e && (#[trigger] r.steps[v]).act is Discard;
            let k = r.steps[v].act->Discard_k;
            lemma_gone_step(r, v, k);
            lemma_gone_range(r, o, v, k);
            lemma_gone_range(r, v + 1, e, k);
            let g = woven(r, m, tx, o, b, xs);
            reveal(keys_as);
            assert(discarded(h, cfg, l, b, k) == given_up(r.at(o), k));
            assert(discarded(h, cfg, l, g, k) == given_up(r.now_state(), k));
            assert(g == b + zs);
            lemma_burst_keys(h, cfg, l, b, zs, k);
        } else {
            reveal(renewed);
            lemma_steps_spent(r, o, e);
        }
    }
}

// =====================================================================================================================
// The datagrams of a transmit
// =====================================================================================================================

/// One step of a poll, on whatever path: a packet that is no probe is counted, within the limit.
#[verifier::spinoff_prover]
proof fn lemma_poll_count(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        poll_act(act),
    ensures
        a.v.burst_sent <= b.v.burst_sent,
        (act matches LdAct::Sent { r, probe, .. } && !probe) ==> b.v.burst_sent == a.v.burst_sent + (act->Sent_r).size && ((act->Sent_r).size > 0
            ==> a.v.burst_sent + (act->Sent_r).size <= BURST),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// The steps of polls lower no count of a burst, and each packet that is no probe is counted: `quic::api_spec::ld_fits::lemma_polls_spent`
/// of a connection of several paths.
pub proof fn lemma_polls_count(r: LdRun, o: int, p: int, j: int)
    requires
        ld_ok(r),
        polls_on(r, o),
        0 <= o <= p <= j <= r.steps.len(),
    ensures
        r.at(p).v.burst_sent <= r.at(j).v.burst_sent,
        unprobing(r, p, j) ==> r.at(p).v.burst_sent + sent_bytes(r, p, j) <= r.at(j).v.burst_sent,
    decreases j - p,
{
    if p < j {
        lemma_polls_count(r, o, p, j - 1);
        lemma_step_at(r, j - 1);
        assert(poll_act(r.steps[j - 1].act)) by {
            reveal(polls_on);
        }
        lemma_poll_count(r.at(j - 1), r.steps[j - 1].act, r.at(j));
        if unprobing(r, p, j) {
            reveal(unprobing);
            assert(unprobing(r, p, j - 1));
        }
    }
}

/// The packets that the steps `p` to `u` sent, none a probe, the last with bytes, fit together in the burst limit as step `p` found it.
pub proof fn lemma_burst_room(r: LdRun, o: int, p: int, u: int)
    requires
        ld_ok(r),
        polls_on(r, o),
        unprobing(r, p, u + 1),
        0 <= o <= p <= u < r.steps.len(),
        r.steps[u].act matches LdAct::Sent { r, .. } && r.size > 0,
    ensures
        r.at(p).v.burst_sent + sent_bytes(r, p, u + 1) <= BURST,
{
    assert(unprobing(r, p, u) && !(r.steps[u].act->Sent_probe)) by {
        reveal(unprobing);
    }
    lemma_polls_count(r, o, p, u);
    lemma_step_at(r, u);
    assert(poll_act(r.steps[u].act)) by {
        reveal(polls_on);
    }
    lemma_poll_count(r.at(u), r.steps[u].act, r.at(u + 1));
}

// =====================================================================================================================
// The act that says where the connection is
// =====================================================================================================================

/// Turning an act's path leaves whether the last act completes the handshake (split from `lemma_turned_counts` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_turned_completes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i < a.len(),
    ensures
        completes(h, cfg, l, turned(a, i, to)) == completes(h, cfg, l, a),
{
    let t = turned(a, i, to);
    let (d, c) = (a.drop_last(), turned(a.drop_last(), i, to));
    lemma_turned_last(a, i, to);
    assert(t.drop_last() =~= c);
    lemma_turned_strip(a, i, to);
    lemma_turned_strip(d, i, to);
    lemma_blind_tls(h, cfg, l, l, t);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, l, l, c);
    lemma_blind_tls(h, cfg, l, l, d);
    reveal(completes);
}

/// `pathed` puts in an act that counts nothing and lets no probe go.
proof fn lemma_turned_counts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        probes(h, turned(a, i, to)) == probes(h, a),
        burst(h, cfg, l, turned(a, i, to), false) == burst(h, cfg, l, a, false),
    decreases a.len(),
{
    let t = turned(a, i, to);
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(t.drop_last() =~= a);
    } else {
        let (d, c) = (a.drop_last(), turned(a.drop_last(), i, to));
        lemma_turned_counts(h, cfg, l, d, i, to);
        assert(t.drop_last() =~= c);
        lemma_turned_completes(h, cfg, l, a, i, to);
    }
}

/// ... so the acts count as much of a burst with it, and let as many probes go.
pub proof fn lemma_turned_burst(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        probes(h, turned(a, i, to)) == probes(h, a),
        burst(h, cfg, l, turned(a, i, to), false) == burst(h, cfg, l, a, false),
{
    lemma_turned_counts(h, cfg, l, a, i, to);
}

/// The probes let go of the acts as `whole_next` keeps them.
pub proof fn lemma_roaded(h: Seq<Ev>, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n,
    ensures
        probes(h, roaded(old, new, c, a, n)) == probes(h, a),
{
    if on_road(old, new, c) {
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if i > 0 {
            lemma_turned_probes(h, a, i, road(new, c));
        }
    }
}

proof fn lemma_turned_probes(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        probes(h, turned(a, i, to)) == probes(h, a),
    decreases a.len(),
{
    let t = turned(a, i, to);
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(t.drop_last() =~= a);
    } else {
        lemma_turned_probes(h, a.drop_last(), i, to);
        assert(t.drop_last() =~= turned(a.drop_last(), i, to));
    }
}

/// ... and what they count of a burst.
proof fn lemma_roaded_burst(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n,
    ensures
        burst(h, cfg, l, roaded(old, new, c, a, n), false) == burst(h, cfg, l, a, false),
{
    if on_road(old, new, c) {
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if i > 0 {
            lemma_turned_burst(h, cfg, l, a, i, road(new, c));
        }
    }
}

/// The path act of a timer (`woven::strayed`) changes neither, nor the spaces given up.
proof fn lemma_strayed_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, a: Seq<Act>)
    ensures
        probes(h, strayed(old, u, new, c, a)) == probes(h, a),
        burst(h, cfg, l, strayed(old, u, new, c, a), false) == burst(h, cfg, l, a, false),
        forall|s: LdState| #[trigger] keys_as(h, cfg, l, strayed(old, u, new, c, a), s) ==> keys_as(h, cfg, l, a, s),
{
    if strays(old, u, new, c) && a.len() > 0 {
        let (i, to) = (a.len() as int, road(new, c));
        lemma_turned_last(a, i, to);
        lemma_turned_probes(h, a, i, to);
        lemma_turned_burst(h, cfg, l, a, i, to);
        let g = strayed(old, u, new, c, a);
        assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == discarded(h, cfg, l, g, k) by {
            lemma_turned_discarded(h, cfg, l, a, i, to, k);
        }
        reveal(keys_as);
    }
}

/// What the acts as `whole_next` keeps them say of the spaces and the burst, the woven ones say.
proof fn lemma_written_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>, n: int)
    requires
        0 <= n,
    ensures
        burst(h, cfg, l, strayed(old, u, new, c, roaded(old, new, c, g, n)), false) == burst(h, cfg, l, g, false),
        forall|s: LdState| #[trigger] keys_as(h, cfg, l, strayed(old, u, new, c, roaded(old, new, c, g, n)), s) ==> keys_as(h, cfg, l, g, s),
{
    hide(roaded);
    let t = roaded(old, new, c, g, n);
    lemma_roaded_keys(h, cfg, l, old, new, c, g, n);
    lemma_roaded_burst(h, cfg, l, old, new, c, g, n);
    lemma_strayed_spent(h, cfg, l, old, u, new, c, t);
}

// =====================================================================================================================
// The datagrams, continued
// =====================================================================================================================

/// One datagram more: a probe counts in neither, any other in both.
#[verifier::spinoff_prover]
proof fn lemma_spent_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, a: Seq<Act>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        0 <= n < xs.len(),
        xs[n] is Sent,
        owed_by(h, a, r.at(stop(r, true, o, xs, n))),
        spent_by(h, cfg, l, a, r.at(stop(r, true, o, xs, n))),
    ensures
        spent_by(h, cfg, l, put(a, xs[n]), r.at(stop(r, true, o, xs, n + 1))),
{
    let ps = xs[n]->Sent_ps;
    let (p, q) = (stop(r, true, o, xs, n), stop(r, true, o, xs, n + 1));
    lemma_far(h, r, true, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n + 1);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    assert(put(a, xs[n]).drop_last() =~= a);
    lemma_polls_count(r, o, p, q);
    if probes(h, a) == 0 || !can_probe(ps) {
        if flying(ps).len() == 0 {
            lemma_ps_len(h[xs[n]->Sent_at as int], ps);
            assert(flown(h[xs[n]->Sent_at as int], ps) =~= Seq::empty());
        } else {
            let u = lemma_sent_flight(h, r, o, b, xs, m, n);
            if !unprobing(r, p, u + 1) {
                lemma_probe_let(h, r, o, b, xs, m, n, u);
            }
            lemma_polls_count(r, o, p, u + 1);
            lemma_polls_count(r, o, u + 1, q);
        }
    }
}

/// ... along the transmit, with recovery's acts at their places or without.
#[verifier::spinoff_prover]
pub proof fn lemma_spent_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        0 <= n <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        owed_by(h, b, r.at(o)),
        spent_by(h, cfg, l, b, r.at(o)),
    ensures
        spent_by(h, cfg, l, weave(r, m, true, o, b, xs, n), r.at(stop(r, true, o, xs, n))),
        spent_by(h, cfg, l, put_all(b, xs.take(n)), r.at(stop(r, true, o, xs, n))),
    decreases n,
{
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let j = stop(r, true, o, xs, n);
    if n == 0 {
        lemma_polls_count(r, o, o, j);
        lemma_run_restart(r, m, o, j);
        lemma_burst_falls(h, cfg, l, b, run_acts(r, m, o, j));
    } else {
        lemma_spent_weave(h, cfg, l, r, o, b, xs, m, n - 1);
        lemma_owed_weave(h, r, o, b, xs, m, n - 1);
        lemma_far(h, r, true, o, b, xs, m, n - 1);
        let i = stop(r, true, o, xs, n - 1);
        let a = weave(r, m, true, o, b, xs, n - 1);
        let zs = xs.take(n);
        assert(zs.drop_last() =~= xs.take(n - 1));
        assert(zs.last() == xs[n - 1]);
        lemma_spent_put(h, cfg, l, r, o, b, xs, m, n - 1, a);
        lemma_spent_put(h, cfg, l, r, o, b, xs, m, n - 1, put_all(b, xs.take(n - 1)));
        lemma_run_restart(r, m, i, j);
        lemma_burst_falls(h, cfg, l, put(a, xs[n - 1]), run_acts(r, m, i, j));
    }
}

/// ... and after the last.
proof fn lemma_spent_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        owed_by(h, b, r.at(o)),
        spent_by(h, cfg, l, b, r.at(o)),
    ensures
        spent_by(h, cfg, l, woven(r, m, true, o, b, xs), r.now_state()),
{
    let n = xs.len() as int;
    let (i, k) = (stop(r, true, o, xs, n), r.steps.len() as int);
    lemma_spent_weave(h, cfg, l, r, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    lemma_polls_count(r, o, i, k);
    lemma_run_restart(r, m, i, k);
    lemma_burst_falls(h, cfg, l, weave(r, m, true, o, b, xs, n), run_acts(r, m, i, k));
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// The connection started no count again from `p` to `q` but for a loss or a PTO of the timer, or for a packet, which is an act of `xs`.
#[verifier::opaque]
spec fn renewed_for(p: SpecQuicServer, q: SpecQuicServer, xs: Seq<Act>) -> bool {
    let (o, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
    renewed(r, o.steps.len() as int) ==> ran_out(r, o.steps.len() as int) || o.now_state().v.burst_sent <= r.now_state().v.burst_sent || exists|v: int|
        0 <= v < xs.len() && (#[trigger] xs[v]) is Opened
}

#[verifier::spinoff_prover]
proof fn lemma_renewed_heard(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, l2: Life, p: SpecQuicServer, q: SpecQuicServer, t: u64)
    requires
        heard_on(p, q, t),
        q.h3s.conn.v_phase_spec() is Open && q.h3s.conn.rs is Some,
        slot_told(h, cfg, l, p) && slot_told(h2, cfg, l2, q),
        l.acts.is_prefix_of(l2.acts),
    ensures
        renewed_for(p, q, l2.acts.skip(l.acts.len() as int)),
{
    reveal(renewed_for);
    if got_new(p.log, q.log) {
        lemma_some_opened(h, h2, cfg, l, l2, p, q);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_renewed_quiet(p: SpecQuicServer, q: SpecQuicServer, xs: Seq<Act>)
    requires
        fired_right(p, q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        renewed_for(p, q, xs),
{
    reveal(renewed_for);
    reveal(fired_right);
    if renewed(q.h3s.conn.ld, p.h3s.conn.ld.steps.len() as int) {
        let e = choose|e: LdEnv| #[trigger] timed_by(p, q, e);
        assert(timed_by(p, q, e));
    }
}

/// So of slot `c` in a unit.
#[verifier::spinoff_prover]
proof fn lemma_renewed_why(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        heard_ok(old, w),
        heard_ok(new, w2),
        new.cfg == old.cfg,
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        w.ls[w.who[c]].acts.is_prefix_of(w2.ls[w.who[c]].acts),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        renewed_for(old.slots[c].q, new.slots[c].q, w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (l, l2) = (w.ls[w.who[c]], w2.ls[w.who[c]]);
    if hears(old, u, new, c) {
        lemma_heard_ran(old, u, new, c);
        assert(slot_told(old.hist, old.cfg, l, p) && slot_told(new.hist, new.cfg, l2, q)) by {
            reveal(heard_ok);
        }
        lemma_renewed_heard(old.hist, new.hist, old.cfg, l, l2, p, q, old.last_now);
    } else {
        lemma_unit_quiet(old, u, new, c);
        lemma_renewed_quiet(p, q, l2.acts.skip(l.acts.len() as int));
    }
}

/// The spaces that the acts `a` gave up are those of recovery's state `s`.
#[verifier::opaque]
spec fn keys_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState) -> bool {
    forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(s, k)
}

/// The acts as `whole_next` keeps them give up the spaces that the woven ones do.
proof fn lemma_roaded_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n,
    ensures
        forall|s: LdState| #[trigger] keys_as(h, cfg, l, roaded(old, new, c, a, n), s) ==> keys_as(h, cfg, l, a, s),
{
    let g = roaded(old, new, c, a, n);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == discarded(h, cfg, l, g, k) by {
        if on_road(old, new, c) {
            reveal(pathed);
            lemma_last_opened(a, n);
            let i = last_opened(a, n);
            if i > 0 {
                lemma_turned_discarded(h, cfg, l, a, i, road(new, c), k);
            }
        }
    }
    reveal(keys_as);
}

/// `pathed`'s act gives no space up.
proof fn lemma_turned_discarded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr, k: PacketKind)
    requires
        0 <= i <= a.len(),
    ensures
        discarded(h, cfg, l, turned(a, i, to), k) == discarded(h, cfg, l, a, k),
{
    let t = turned(a, i, to);
    lemma_turned_last(a, i, to);
    lemma_turned_strip(a, i, to);
    if k is Initial {
        if discarded(h, cfg, l, a, k) {
            let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(t[if x < i { x } else { x + 1 }] == a[x]);
        }
        if discarded(h, cfg, l, t, k) {
            let y = choose|y: int| 0 <= y < t.len() && ((#[trigger] t[y]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(y != i);
            assert(a[if y < i { y } else { y - 1 }] == t[y]);
        }
    } else if k is Handshake {
        lemma_blind_tls(h, cfg, l, l, t);
        lemma_blind_tls(h, cfg, l, l, a);
    }
}

/// A transmit of the slot's own.
#[verifier::spinoff_prover]
proof fn lemma_spent_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls) && tps_as(led_of(run, units, i + 1).0, ls),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        spent_by(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld.now_state()),
    ensures
        spent_by(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], run[i + 1].slots[c].q.h3s.conn.ld.now_state()),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_open_any(h, cfg, run, units, i, c);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == w2.ls[j].acts[w.ls[j].acts.len() + v]);
    }
    lemma_open_polled(h, cfg, run, units, i, c);
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_spent_woven(h, cfg, ls[j], r, o, b, xs, m);
    lemma_roaded_burst(h, cfg, ls[j], old, new, c, woven(r, m, true, o, b, xs), b.len() as int);
}

/// ... of a unit of the run.
#[verifier::spinoff_prover]
proof fn lemma_other_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(run[i + 1].slots[c].q.h3s.conn.ld),
    ensures
        renewed_for(
            run[i].slots[c].q,
            run[i + 1].slots[c].q,
            led_of(run, units, i + 1).0.ls[led_of(run, units, i).0.who[c]].acts.skip(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts.len() as int),
        ),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i + 1);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_has_rs(h, cfg, run, units, i, c);
    lemma_has_rs(h, cfg, run, units, i + 1, c);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i + 1);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && w.ls[j].acts.is_prefix_of(w2.ls[j].acts)) by {
        reveal(unit_at);
        lemma_led_step(h, cfg, run, units, i);
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
    lemma_renewed_why(old, u, new, w, w2, c);
}

/// `lemma_open_any`, with what `whole_next` makes of the woven acts told as what it does not change: the burst, and the spaces.
#[verifier::spinoff_prover]
proof fn lemma_open_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
            let j = w.who[c];
            let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let (o, b, xs) = (e.steps.len() as int, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            let (whole, g) = (whole_of(run, units, i + 1)[j], woven(r, m, units[i] is Transmit, o, b, xs));
            &&& run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& w2.who[c] == j && 0 <= j < w.ls.len() <= w2.ls.len() && w.ls[j].acts.len() <= w2.ls[j].acts.len()
            &&& starts_at(h, r, units[i] is Transmit, o, b, xs, m)
            &&& r.at(o) == e.now_state() && r.grew(e)
            &&& b.len() > 0
            &&& burst(h, cfg, l, whole, false) == burst(h, cfg, l, g, false)
            &&& forall|s: LdState| #[trigger] keys_as(h, cfg, l, whole, s) ==> keys_as(h, cfg, l, g, s)
        }),
{
    hide(server_ok_run);
    hide(woven);
    lemma_open_any(h, cfg, run, units, i, c);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
    let (o, b, xs) = (e.steps.len() as int, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_written_spent(h, cfg, l, run[i], units[i], run[i + 1], c, woven(r, m, units[i] is Transmit, o, b, xs), b.len() as int);
}

/// Any other unit.
#[verifier::spinoff_prover]
proof fn lemma_spent_other(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls) && tps_as(led_of(run, units, i + 1).0, ls),
        !(units[i] matches Unit::Transmit { slot, .. } && slot == c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        spent_by(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld.now_state()),
    ensures
        spent_by(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], run[i + 1].slots[c].q.h3s.conn.ld.now_state()),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_open_spent(h, cfg, ls[j], run, units, i, c);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i);
    if u is Transmit {
        lemma_transmit_acts(h, cfg, run, units, i, j);
        lemma_alone(old, w, u->Transmit_slot, c);
    }
    lemma_unit_unsent(h, cfg, run, units, i, j, w.ls[j].acts.len() as int);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_other_why(h, cfg, run, units, i, c);
    assert(renewed(r, o) ==> ran_out(r, o) || r.at(o).v.burst_sent <= r.now_state().v.burst_sent || exists|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Opened)
        by {
        reveal(renewed_for);
    }
    lemma_home_tally(h, cfg, ls, run, units, i, c);
    lemma_home_tally(h, cfg, ls, run, units, i + 1, c);
    assert(keys_as(h, cfg, ls[j], b, r.at(o)) && keys_as(h, cfg, ls[j], whole_of(run, units, i + 1)[j], r.now_state())) by {
        reveal(keys_as);
    }
    let g = woven(r, m, u is Transmit, o, b, xs);
    lemma_spent_still(h, cfg, ls[j], r, m, u is Transmit, o, b, xs, m);
}

/// ... and one that the unit made: it has sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_spent_born(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        burst(h, cfg, l, whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], false) == 0,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_led_heard(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i + 1);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(j >= w.ls.len() && j < w2.ls.len()) by {
        lemma_leads(old, u, new, w, w2, h, c);
        reveal(unit_at);
    }
    if u is Transmit {
        lemma_transmit_acts(h, cfg, run, units, i, j);
    }
    lemma_unit_unsent(h, cfg, run, units, i, j, 0);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    let zs = lemma_woven_tail(h, r, m, u is Transmit, o, Seq::empty(), w2.ls[j].acts.skip(0), m);
    lemma_burst_falls(h, cfg, l, Seq::empty(), zs);
    lemma_roaded_burst(h, cfg, l, old, new, c, woven(r, m, u is Transmit, o, Seq::empty(), w2.ls[j].acts.skip(0)), 0);
}

/// At every view, the acts of a life count no more of a burst than its open connection, wherever its client is.
#[verifier::spinoff_prover]
pub proof fn lemma_spent_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        spent_by(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld.now_state()),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        if led_of(run, units, i).0.who.contains_key(c) {
            lemma_open_any(h, cfg, run, units, i, c);
            lemma_tps_back(h, cfg, ls, run, units, i);
            lemma_spent_upto(h, cfg, ls, run, units, i, c);
            if units[i] is Transmit && units[i]->Transmit_slot == c {
                lemma_spent_sent(h, cfg, ls, run, units, i, c);
            } else {
                lemma_spent_other(h, cfg, ls, run, units, i, c);
            }
        } else {
            lemma_spent_born(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, i, c);
        }
    }
}

} // verus!
