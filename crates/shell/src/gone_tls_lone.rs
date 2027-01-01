//! `gone_tls`'s end whose last packet may have acknowledged, where no other of its datagram did: `lone_last`. A module of its own, for the rlimit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_told::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::{rtt_base, rtt_init};
use tls::config::SpecCertChain;
use quic::api_spec::conn_vocab::unfold::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{ran_ok, tls_fold};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::api_spec::qs_acts::got_pkts;
use crate::slept::lemma_went_on;
use crate::h3_told::is_said;
use crate::gone_first::{lemma_from_home, lemma_unit_rec};
use crate::gone_lone::lone_before;
use quic::api_spec::conn_api::SpecPathRtt;
use quictls::api_spec::qs_view::SpecRand;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use tls::flight::SpecTlsEvent;
use crate::gone_tls::*;
use crate::gone_spread::*;
use crate::gone_tls::mild;

verus! {

/// `a[j]` is the last packet opened, before TLS failed at `e`, and it has us retire no connection ID. What it and the others of its datagram
/// acknowledged is no matter: a call processes every frame of its packets before it reads TLS, so the round trip is the one they all left.
/// An earlier datagram was opened before it, and a 1-RTT one was taken when the handshake had been complete before the turn (as in
/// `lone_last`).
#[verifier::opaque]
pub open spec fn read_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    exists|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| j < i < a.len() ==> !((#[trigger] a[i]) is Opened))
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened && a[i]->Opened_at != a[j]->Opened_at) && (a[j]->Opened_p.kind is OneRtt ==> hs_complete(h, cfg, l, before_tick(a.take(j))))
        && (forall|f: int| 0 <= f < a[j]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] a[j]->Opened_p.frames[f]))
}

/// The datagram of unit `u`, which heard the connection of slot `c` and ended it for TLS.
pub(crate) proof fn lemma_lone_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, k: int)
    requires
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
        hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        // A packet the call took: no 1-RTT one, unless the handshake had been complete. So the pump, which takes 1-RTT packets as
        // the handshake completes, took none.
        old.slots[c].q.log.len() <= k < new.slots[c].q.log.len(),
        new.slots[c].q.log[k] is Got,
        new.slots[c].q.log[k]->Got_p.kind is OneRtt ==> quictls::api_spec::qs_acts::done_at(old.slots[c].q.tls.cfg, old.slots[c].q.tls.tp,
            old.slots[c].q.log),
    ensures
        u is Datagram,
        delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
{
    reveal(hears);
    match u {
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            assert(e == c);
            crate::heard_step::lemma_pump_rx(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            reveal(quictls::api_spec::qs_late::late);
            reveal(quictls::api_spec::qs_late::app_only);
            assert(false);
        },
        _ => {},
    }
}

/// Every packet the log took from `n` on has mild frames.
#[verifier::opaque]
pub(crate) open spec fn mild_gots(log: Seq<TlsCall>, n: int) -> bool {
    forall|i: int| n <= i < log.len() && (#[trigger] log[i]) is Got ==> mild_frames(log[i]->Got_p.frames)
}

/// The call's acts but the one at `v` are mild.
#[verifier::opaque]
pub(crate) open spec fn mild_but(f0: Seq<Act>, f1: Seq<Act>, v: int) -> bool {
    forall|w: int| f0.len() <= w < f1.len() && w != v ==> mild(#[trigger] f1[w])
}

/// The act at `v` of the call: no clock read between the call's first act and it, and, for a 1-RTT packet, the handshake complete
/// before the turn's.
#[verifier::opaque]
pub(crate) open spec fn taken_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f0: Seq<Act>, f1: Seq<Act>, v: int, k: PacketKind) -> bool {
    &&& f0.is_prefix_of(f1) && f0.len() <= v < f1.len() && f1[v] is Opened
    &&& forall|i: int| f0.len() <= i < v ==> !(#[trigger] f1[i] is Tick)
    &&& k is OneRtt ==> hs_complete(h, cfg, l, before_tick(a.take(v)))
}

/// The unit's acts are none of recovery's.
proof fn lemma_unit_plain(ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat)
    requires
        0 <= n <= log.len(),
        said_only(ss),
    ensures
        all_plain(log_acts(log, n, log.len() as int, at, r, m) + ss),
{
    reveal(said_only);
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    lemma_log_plain(log, n, log.len() as int, at, r, m);
    assert forall|t: int| 0 <= t < (ys + ss).len() implies !is_rec(#[trigger] (ys + ss)[t]) by {
        if t >= ys.len() {
            assert((ys + ss)[t] == ss[t - ys.len()]);
        }
    }
}

/// The act of the packet at `i`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_call_act(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, i: int) -> (v: int)
    requires
        spread(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= i < log.len(),
        log[i] is Got,
        said_only(ss),
    ensures
        f0.len() <= v < f1.len(),
        f1[v] is Opened && f1[v]->Opened_at == at && f1[v]->Opened_p == log[i]->Got_p,
        rank_in(f0, f1, v) < log_acts(log, n, log.len() as int, at, r, m).len(),
        rank_in(f0, f1, v) == log_acts(log, n, i, at, r, m).len(),
{
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    lemma_unit_plain(ss, log, n, at, r, m);
    let t = log_acts(log, n, i, at, r, m).len() as int;
    assert(kept(log[i]));
    crate::gone_lone::lemma_log_pos(log, n, log.len() as int, at, r, m, i);
    assert((ys + ss)[t] == ys[t]);
    lemma_spread_of(f0, f1, ys + ss, t)
}

/// Every opened act of the call is of one of its packets.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_act_got(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, w: int) -> (i: int)
    requires
        spread(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= log.len(),
        said_only(ss),
        f0.len() <= w < f1.len(),
        f1[w] is Opened,
    ensures
        n <= i < log.len() && log[i] is Got,
        f1[w]->Opened_at == at && f1[w]->Opened_p == log[i]->Got_p,
        rank_in(f0, f1, w) == log_acts(log, n, i, at, r, m).len(),
{
    reveal(said_only);
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    lemma_unit_plain(ss, log, n, at, r, m);
    let t = lemma_spread_at(f0, f1, ys + ss, w);
    assert((ys + ss)[t] is Opened);
    assert(t < ys.len()) by {
        if t >= ys.len() {
            assert((ys + ss)[t] == ss[t - ys.len()]);
        }
    }
    assert((ys + ss)[t] == ys[t]);
    let i = crate::gone_lone::lemma_log_got(log, n, log.len() as int, at, r, m, t);
    crate::gone_lone::lemma_log_pos(log, n, log.len() as int, at, r, m, i);
    i
}

/// No clock read stands between the acts before the call and one of its packets'.
#[verifier::spinoff_prover]
proof fn lemma_untimed(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, v: int)
    requires
        spread(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= log.len(),
        said_only(ss),
        f0.len() <= v < f1.len(),
        rank_in(f0, f1, v) < log_acts(log, n, log.len() as int, at, r, m).len(),
    ensures
        forall|i: int| f0.len() <= i < v ==> !(#[trigger] f1[i] is Tick),
{
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    lemma_unit_plain(ss, log, n, at, r, m);
    lemma_log_plain(log, n, log.len() as int, at, r, m);
    assert forall|i: int| f0.len() <= i < v implies !(#[trigger] f1[i] is Tick) by {
        if !is_rec(f1[i]) {
            let t = lemma_spread_at(f0, f1, ys + ss, i);
            lemma_rank_less(f0, f1, i, v);
            assert((ys + ss)[t] == ys[t]);
        }
    }
}

/// A packet of the call, at `k`, that had a frame to be read, where `lone_last` holds: it is the packet that speaks of, at `v` of the life.
/// The call's others are mild, and so is what was opened from `e` on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>,
    n: int, at: int, r: int, m: nat, k: int) -> (v: int)
    requires
        spread(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len(),
        log[k] is Got,
        !mild_frames(log[k]->Got_p.frames),
        said_only(ss),
        crate::gone_lone::lone_last(h, cfg, l, a, e),
        agree(f1, a),
        f0.len() <= e <= f1.len(),
    ensures
        taken_at(h, cfg, l, a, f0, f1, v, log[k]->Got_p.kind),
        mild_but(f0, f1, v),
        mild_from(f1, e),
        f0.len() <= v < f1.len() && f1[v] is Opened,
        forall|f: int| 0 <= f < f1[v]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] f1[v]->Opened_p.frames[f]),
{
    reveal(crate::gone_lone::lone_last);
    reveal(agree);
    let j = choose|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| 0 <= i < a.len() && i != j
            && (#[trigger] a[i]) is Opened && (j < i || a[i]->Opened_at == a[j]->Opened_at) ==> mild(a[i]))
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened && a[i]->Opened_at != a[j]->Opened_at) && (a[j]->Opened_p.kind is OneRtt ==> hs_complete(h, cfg, l, before_tick(a.take(j))))
        && (forall|f: int| 0 <= f < a[j]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] a[j]->Opened_p.frames[f]));
    let v = lemma_call_act(f0, f1, ss, log, n, at, r, m, k);
    assert(a[v] == f1[v]);
    assert(!mild(a[v]));
    if v != j {
        assert(v < j && a[v]->Opened_at != a[j]->Opened_at);
        assert(a[j] == f1[j]);
        let i = lemma_act_got(f0, f1, ss, log, n, at, r, m, j);
        assert(false);
    }
    assert(mild_but(f0, f1, v)) by {
        reveal(mild_but);
        assert forall|w: int| f0.len() <= w < f1.len() && w != v implies mild(#[trigger] f1[w]) by {
            if f1[w] is Opened {
                let i = lemma_act_got(f0, f1, ss, log, n, at, r, m, w);
                assert(a[w] == f1[w]);
            }
        }
    }
    assert forall|w: int| e <= w < f1.len() implies mild(#[trigger] f1[w]) by {
        if f1[w] is Opened {
            assert(a[w] == f1[w]);
        }
    }
    lemma_untimed(f0, f1, ss, log, n, at, r, m, v);
    lemma_spread_head(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss);
    reveal(taken_at);
    v
}

/// No act of a log is loss recovery's.
pub(crate) proof fn lemma_log_plain(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n && k <= log.len(),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> !is_rec(#[trigger] log_acts(log, n, k, at, r, m)[v])
            && !(log_acts(log, n, k, at, r, m)[v] is Tick),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_plain(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k - 1, at, r, m);
        let ys = log_acts(log, n, k, at, r, m);
        assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
        assert(!kept(log[k - 1]) ==> ys == xs);
        assert forall|v: int| 0 <= v < ys.len() implies !is_rec(#[trigger] ys[v]) && !(ys[v] is Tick) by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            } else {
                assert(kept(log[k - 1]));
            }
        }
    }
}

/// Acts `a` with no clock read from `m` on were before their last one in the first `m`.
proof fn lemma_before_bound(a: Seq<Act>, m: int) -> (n: int)
    requires
        0 <= m <= a.len(),
        forall|i: int| m <= i < a.len() ==> !(#[trigger] a[i] is Tick),
    ensures
        0 <= n <= m,
        before_tick(a) == a.take(n),
    decreases a.len(),
{
    if a.len() == m {
        crate::came::lemma_before_prefix(a)
    } else {
        let b = a.drop_last();
        assert(!(a[a.len() - 1] is Tick));
        assert forall|i: int| m <= i < b.len() implies !(#[trigger] b[i] is Tick) by {
            assert(b[i] == a[i]);
        }
        let n = lemma_before_bound(b, m);
        assert(b.take(n) =~= a.take(n));
        n
    }
}

/// A handshake complete before the turn of an act of the call was complete before the call.
#[verifier::spinoff_prover]
proof fn lemma_lone_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f0: Seq<Act>, f1: Seq<Act>, v: int)
    requires
        f0.is_prefix_of(f1),
        agree(f1, a),
        f0.len() <= v < f1.len(),
        f1[v] is Opened,
        forall|i: int| f0.len() <= i < v ==> !(#[trigger] f1[i] is Tick),
        tls(h, cfg, l, f0).2 is None,
        hs_complete(h, cfg, l, before_tick(a.take(v))),
    ensures
        hs_complete(h, cfg, l, f0),
{
    hide(crate::master::tls);
    hide(tls_fold);
    reveal(agree);
    let b = a.take(v);
    assert(v < a.len());
    assert forall|i: int| 0 <= i < v implies #[trigger] b[i] == f1[i] by {
        assert(a[i] == f1[i]);
    }
    assert forall|i: int| f0.len() <= i < b.len() implies !(#[trigger] b[i] is Tick) by {
        assert(b[i] == f1[i]);
    }
    let n = lemma_before_bound(b, f0.len() as int);
    assert forall|i: int| 0 <= i < n implies b.take(n)[i] == f0.take(n)[i] by {
        assert(b[i] == f1[i]);
        assert(f1[i] == f0[i]);
    }
    assert(b.take(n) =~= f0.take(n));
    crate::heard_fold::lemma_tls_raw(h, cfg, l, f0.take(n));
    crate::heard_fold::lemma_tls_raw(h, cfg, l, f0);
    assert(crate::heard::raw(h, f0.take(n)) =~= crate::heard::raw(h, f0).take(n));
    quictls::api_spec::qs_late::lemma_done_stays(cfg.chains, l.tp, crate::heard::raw(h, f0), n);
}

/// A packet the call took, at `k` of the log, that had a frame to be read.
#[verifier::opaque]
pub(crate) open spec fn told_of(o: Seq<TlsCall>, log: Seq<TlsCall>, k: int) -> bool {
    &&& o.len() <= k < log.len()
    &&& log[k] is Got
    &&& !mild_frames(log[k]->Got_p.frames)
}

/// ... so the unit that took the packet was a datagram: the handshake, as the slot's log tells it, had been complete if it was a
/// 1-RTT one.
#[verifier::spinoff_prover]
proof fn lemma_lone_unit_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f0: Seq<Act>, f1: Seq<Act>, v: int,
    old: SpecServer, u: Unit, new: SpecServer, c: ConnId, k: int)
    requires
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
        hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        old.slots[c].q.log.len() <= k < new.slots[c].q.log.len() && new.slots[c].q.log[k] is Got,
        old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp,
        tls(h, cfg, l, f0) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
        tls(h, cfg, l, f0).2 is None,
        agree(f1, a),
        taken_at(h, cfg, l, a, f0, f1, v, new.slots[c].q.log[k]->Got_p.kind),
    ensures
        u is Datagram,
        delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
        quic::conn::conn_ld_ok(new.slots[c].q.h3s.conn),
{
    reveal(taken_at);
    if new.slots[c].q.log[k]->Got_p.kind is OneRtt {
        lemma_lone_done(h, cfg, l, a, f0, f1, v);
        assert(quictls::api_spec::qs_acts::done_at(cfg.chains, l.tp, old.slots[c].q.log));
    }
    lemma_lone_unit(old, u, new, c, k);
    reveal(quictls::api_spec::qs_step::receive_step);
}

/// What both arms of `lemma_lone_call` are of, as one fact (the rlimit).
#[verifier::opaque]
pub(crate) open spec fn lone_pre(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>) -> bool {
    &&& server_ok_run(h, cfg, run, units)
    &&& run_ok(h, cfg, run, units)
    &&& 0 <= m < units.len()
    &&& run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c)
    &&& run[m].slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
    &&& led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j
    &&& led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j
    &&& 0 <= j < led_of(run, units, m).0.ls.len()
    &&& 0 <= j < led_of(run, units, m + 1).0.ls.len()
    &&& ls[j].acts == whole_of(run, units, units.len() as int)[j]
    &&& tps_as(led_of(run, units, units.len() as int).0, ls)
    &&& stayed(h, led_of(run, units, units.len() as int).0, j, x)
    &&& one_address(h, ls[j], x)
    &&& ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now)
    &&& unit_ok(run[m], units[m], run[m + 1])
    &&& !(units[m] is Observe)
    &&& units[m] is Datagram || units[m] is Pump
    &&& est_before(h, cfg, ls[j], whole_of(run, units, m)[j], run[m].slots[c], x)
    &&& tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None
    &&& hears(run[m], units[m], run[m + 1], c)
    &&& viewed_tls(h, cfg, run, units, ls, m, c, j)
    &&& viewed_tls(h, cfg, run, units, ls, m + 1, c, j)
    &&& crate::gone_lone::lone_last(h, cfg, ls[j], a, e) || read_last(h, cfg, ls[j], a, e)
    &&& tls_failed_at(h, cfg, ls[j], a, e)
    &&& agree(whole_of(run, units, m + 1)[j], a)
    &&& homebody(h, whole_of(run, units, m + 1)[j], x)
    &&& whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts)
    &&& 0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e
    &&& tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some
}

/// The call that took such a packet: it is at `v` of the life.
#[verifier::spinoff_prover]
proof fn lemma_lone_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>, k: int) -> (v: int)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        crate::gone_lone::lone_last(h, cfg, ls[j], a, e),
        told_of(run[m].slots[c].q.log, run[m + 1].slots[c].q.log, k),
    ensures
        taken_at(h, cfg, ls[j], a, whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], v, run[m + 1].slots[c].q.log[k]->Got_p.kind),
        mild_from(whole_of(run, units, m + 1)[j], e),
        one_kept(run[m].slots[c].q.log, run[m + 1].slots[c].q.log, k),
{
    reveal(lone_pre);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let (r1, at, r) = lemma_unit_step(h, cfg, run, units, m, c, j);
    let cnt = led_of(run, units, m).0.ls[j].acts.len();
    lemma_call_log(p, q, run[m].last_now);
    reveal(told_of);
    let v = lemma_lone_one(h, cfg, ls[j], a, e, f0, f1, r1, q.log, p.log.len() as int, at, r, cnt, k);
    lemma_one_kept(f0, f1, r1, p.log, q.log, at, r, cnt, v, k);
    v
}

/// ... so the unit was a datagram, and its last packet retires nothing.
#[verifier::spinoff_prover]
proof fn lemma_lone_dgram(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>, k: int, v: int)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        run[m].slots[c].q.log.len() <= k < run[m + 1].slots[c].q.log.len() && run[m + 1].slots[c].q.log[k] is Got,
        taken_at(h, cfg, ls[j], a, whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], v, run[m + 1].slots[c].q.log[k]->Got_p.kind),
        one_kept(run[m].slots[c].q.log, run[m + 1].slots[c].q.log, k),
    ensures
        units[m] is Datagram,
        delivered(run[m], c, units[m]->Datagram_d, units[m]->Datagram_from, units[m]->Datagram_now, units[m]->Datagram_rnd, run[m + 1]),
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
{
    reveal(lone_pre);
    let p = run[m].slots[c].q;
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    assert(p.tls.cfg == cfg.chains && p.tls.tp == ls[j].tp && tls(h, cfg, ls[j], f0) == tls_fold(cfg.chains, ls[j].tp, p.log)) by {
        reveal(viewed_tls);
    }
    lemma_lone_unit_at(h, cfg, ls[j], a, f0, f1, v, run[m], units[m], run[m + 1], c, k);
    lemma_lone_kept(h, cfg, run, units, m, c, k);
}

/// ... and the round trip after it is that of the server.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_call_got(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>, k: int)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        crate::gone_lone::lone_last(h, cfg, ls[j], a, e),
        told_of(run[m].slots[c].q.log, run[m + 1].slots[c].q.log, k),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    let f1 = whole_of(run, units, m + 1)[j];
    let v = lemma_lone_there(h, cfg, run, units, ls, m, c, j, x, e, a, k);
    assert(run[m].slots[c].q.log.len() <= k < run[m + 1].slots[c].q.log.len() && run[m + 1].slots[c].q.log[k] is Got) by {
        reveal(told_of);
    }
    lemma_lone_dgram(h, cfg, run, units, ls, m, c, j, x, e, a, k, v);
    lemma_lone_full(h, cfg, run, units, ls, m, c, j, x, e, a);
    assert(homebody(h, f1, x) && 0 <= e <= f1.len()) by {
        reveal(lone_pre);
    }
    lemma_mild_rtt(h, cfg, ls[j], f1, e, x);
}

/// Such a datagram ended the connection of life `j` amid its own packets (`ending_heard::cuts_here`).
#[verifier::spinoff_prover]
proof fn lemma_lone_cuts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        units[m] is Datagram,
        delivered(run[m], c, units[m]->Datagram_d, units[m]->Datagram_from, units[m]->Datagram_now, units[m]->Datagram_rnd, run[m + 1]),
    ensures
        crate::ending_heard::cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
        leader(led_of(run, units, m + 1).0, j) == c,
        shell_route(run[m], units[m]->Datagram_d, units[m]->Datagram_from) == quic::route::SpecRoute::Existing(c),
{
    reveal(lone_pre);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let w1 = led_of(run, units, m + 1).0;
    lemma_lone_pre(h, cfg, run, units, ls, m, c, j, x);
    let (l, f0, s) = (ls[j], whole_of(run, units, m)[j], old.slots[c]);
    assert(counts_seen(h, cfg, l, f0, s, now, x) && s.q.h3s.conn.rs is Some) by {
        reveal(crate::gone_lone::lone_before);
    }
    crate::gone_first::lemma_slot_lone(h, cfg, l, f0, s, now, x);
    assert(crate::home_ack::one_addr(s.addrs, 0, x)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    crate::ending_heard::lemma_cut_there(old, c, d, from, now, rnd, new);
    assert(led(w1, j) && leader(w1, j) == c) by {
        lemma_led_heard(h, cfg, run, units, m + 1);
        reveal(world_ok);
    }
    assert(shell_route(old, d, from) == quic::route::SpecRoute::Existing(c)) by {
        reveal(hears);
    }
}

/// ... and every frame of it ran (`gone_lone::lemma_full_est`).
#[verifier::spinoff_prover]
proof fn lemma_lone_full(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        units[m] is Datagram,
        delivered(run[m], c, units[m]->Datagram_d, units[m]->Datagram_from, units[m]->Datagram_now, units[m]->Datagram_rnd, run[m + 1]),
    ensures
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j], x)),
{
    reveal(lone_pre);
    let p = run[m].slots[c].q;
    let (r1, at, r) = lemma_unit_step(h, cfg, run, units, m, c, j);
    lemma_stayed_at(h, cfg, run, units, ls, m + 1, units.len() as int, j, x);
    lemma_lone_cuts(h, cfg, run, units, ls, m, c, j, x, e, a);
    lemma_lone_over(h, cfg, run, units, ls, m + 1, c, j);
    assert(ran_ok(p.log, p.tls) && p.tls.cfg == cfg.chains && p.tls.tp == ls[j].tp && tls_fold(cfg.chains, ls[j].tp, p.log).2 is None) by {
        reveal(viewed_tls);
    }
    crate::gone_lone::lemma_full_est(h, cfg, ls, run, units, m, j, x, r1);
}

/// With every packet taken mild the call's acts are mild, and its log quiet.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_none_mild(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        hears(run[m], units[m], run[m + 1], c),
        !(units[m] is Observe),
        run[m].slots[c].q.log.len() <= run[m + 1].slots[c].q.log.len(),
        mild_gots(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int),
    ensures
        ({
            let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            &&& f0.is_prefix_of(f1) && mild_from(f1, f0.len() as int)
            &&& quictls::qsg::tls_rtt::quiet_from(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int)
        }),
{
    hide(server_ok_run);
    hide(log_acts);
    let n = run[m].slots[c].q.log.len() as int;
    let (r1, at, r) = lemma_unit_step(h, cfg, run, units, m, c, j);
    let cnt = led_of(run, units, m).0.ls[j].acts.len();
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let log = run[m + 1].slots[c].q.log;
    lemma_mild_call(f0, f1, r1, log, n, at, r, cnt);
}

/// ... from the log.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_mild_call(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat)
    requires
        spread(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= log.len(),
        said_only(ss),
        mild_gots(log, n),
    ensures
        f0.is_prefix_of(f1) && mild_from(f1, f0.len() as int),
        quictls::qsg::tls_rtt::quiet_from(log, n),
{
    reveal(mild_gots);
    lemma_spread_head(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss);
    assert forall|w: int| f0.len() <= w < f1.len() implies mild(#[trigger] f1[w]) by {
        if f1[w] is Opened {
            let i = lemma_act_got(f0, f1, ss, log, n, at, r, m, w);
            assert(mild_frames(log[i]->Got_p.frames));
        }
    }
    assert forall|i: int| n <= i < log.len() implies (#[trigger] log[i] matches TlsCall::Got { p, .. } ==> quictls::qsg::born_rtt::rtt_quiet(p.frames)) by {
        if log[i] is Got {
            let fs = log[i]->Got_p.frames;
            assert(mild_frames(fs));
            assert forall|v: int| 0 <= v < fs.len() implies !((#[trigger] fs[v]) is Ack) && !(fs[v] is PathResponse) by {}
        }
    }
}

/// ... where every packet the log took is mild.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_call_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        mild_gots(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    hide(server_ok_run);
    reveal(lone_pre);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let n = p.log.len() as int;
    lemma_call_log(p, q, run[m].last_now);
    lemma_lone_none_mild(h, cfg, run, units, m, c, j);
    assert forall|i: int| p.log.len() <= i < q.log.len() implies (#[trigger] q.log[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)) by {
        reveal(mild_gots);
    }
    lemma_new_retires(h, cfg, run, units, m, c);
    reveal(est_before);
    lemma_quiet_rtt(h, cfg, l, p, q, run[m].last_now, f0, f1, e, x);

}

/// The last packet of the call, at `k` of the log, is the packet that `read_last` speaks of, at `v` of the life; nothing was opened from `e` on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_read_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>,
    n: int, at: int, r: int, m: nat, k: int) -> (v: int)
    requires
        spread(f0, f1, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len(),
        log[k] is Got,
        last_got(log, k),
        said_only(ss),
        read_last(h, cfg, l, a, e),
        agree(f1, a),
        f0.is_prefix_of(f1),
        f0.len() <= e <= f1.len(),
    ensures
        taken_at(h, cfg, l, a, f0, f1, v, log[k]->Got_p.kind),
        mild_from(f1, e),
        f0.len() <= v < f1.len() && f1[v] is Opened,
        f1[v]->Opened_p == log[k]->Got_p,
        forall|f: int| 0 <= f < f1[v]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] f1[v]->Opened_p.frames[f]),
{
    reveal(read_last);
    reveal(agree);
    let j = choose|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| j < i < a.len() ==> !((#[trigger] a[i]) is Opened))
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened && a[i]->Opened_at != a[j]->Opened_at) && (a[j]->Opened_p.kind is OneRtt ==> hs_complete(h, cfg, l, before_tick(a.take(j))))
        && (forall|f: int| 0 <= f < a[j]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] a[j]->Opened_p.frames[f]));
    let v = lemma_call_act(f0, f1, ss, log, n, at, r, m, k);
    assert(a[v] == f1[v]);
    if v < j {
        assert(a[j] == f1[j]);
        let i = lemma_act_got(f0, f1, ss, log, n, at, r, m, j);
        lemma_rank_less(f0, f1, v, j);
        if i < k {
            crate::gone_lone::lemma_log_pos(log, n, k, at, r, m, i);
        }
        assert(false);
    }
    assert(v == j);
    assert forall|w: int| e <= w < f1.len() implies mild(#[trigger] f1[w]) by {
        if f1[w] is Opened {
            assert(a[w] == f1[w]);
        }
    }
    lemma_untimed(f0, f1, ss, log, n, at, r, m, v);
    reveal(taken_at);
    v
}

/// ... of unit `m` of the run.
#[verifier::spinoff_prover]
proof fn lemma_read_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>, k: int) -> (v: int)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        read_last(h, cfg, ls[j], a, e),
        run[m].slots[c].q.log.len() <= k < run[m + 1].slots[c].q.log.len(),
        run[m + 1].slots[c].q.log[k] is Got,
        last_got(run[m + 1].slots[c].q.log, k),
    ensures
        taken_at(h, cfg, ls[j], a, whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], v, run[m + 1].slots[c].q.log[k]->Got_p.kind),
        mild_from(whole_of(run, units, m + 1)[j], e),
        one_kept(run[m].slots[c].q.log, run[m + 1].slots[c].q.log, k),
{
    reveal(lone_pre);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let (r1, at, r) = lemma_unit_step(h, cfg, run, units, m, c, j);
    let cnt = led_of(run, units, m).0.ls[j].acts.len();
    lemma_call_log(p, q, run[m].last_now);
    let n = p.log.len() as int;
    lemma_spread_head(f0, f1, log_acts(q.log, n, q.log.len() as int, at, r, cnt) + r1);
    let v = lemma_read_one(h, cfg, ls[j], a, e, f0, f1, r1, q.log, n, at, r, cnt, k);
    assert(one_kept(p.log, q.log, k)) by {
        reveal(one_kept);
        assert forall|i: int, f: int| n <= i < q.log.len() && q.log[i] is Got && last_got(q.log, i) && 0 <= f < q.log[i]->Got_p.frames.len()
            implies !quic::conn::retires(#[trigger] q.log[i]->Got_p.frames[f]) by {
            assert(!(i < k));
            assert(!(k < i));
        }
    }
    v
}

/// ... and the round trip after it is that of the server.
#[verifier::spinoff_prover]
proof fn lemma_read_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>, k: int)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
        read_last(h, cfg, ls[j], a, e),
        run[m].slots[c].q.log.len() <= k < run[m + 1].slots[c].q.log.len(),
        run[m + 1].slots[c].q.log[k] is Got,
        last_got(run[m + 1].slots[c].q.log, k),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    let f1 = whole_of(run, units, m + 1)[j];
    let v = lemma_read_there(h, cfg, run, units, ls, m, c, j, x, e, a, k);
    lemma_lone_dgram(h, cfg, run, units, ls, m, c, j, x, e, a, k, v);
    lemma_lone_full(h, cfg, run, units, ls, m, c, j, x, e, a);
    assert(homebody(h, f1, x) && 0 <= e <= f1.len()) by {
        reveal(lone_pre);
    }
    lemma_mild_rtt(h, cfg, ls[j], f1, e, x);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    let n = run[m].slots[c].q.log.len() as int;
    let log = run[m + 1].slots[c].q.log;
    if mild_gots(log, n) {
        lemma_lone_call_none(h, cfg, run, units, ls, m, c, j, x, e, a);
    } else {
        let k = choose|k: int| n <= k < log.len() && (#[trigger] log[k]) is Got && !mild_frames(log[k]->Got_p.frames);
        assert(told_of(run[m].slots[c].q.log, log, k)) by {
            reveal(mild_gots);
            reveal(told_of);
        }
        assert(0 <= n <= k < log.len() && log[k] is Got) by {
            reveal(told_of);
        }
        assert(crate::gone_lone::lone_last(h, cfg, ls[j], a, e) || read_last(h, cfg, ls[j], a, e)) by {
            reveal(lone_pre);
        }
        if crate::gone_lone::lone_last(h, cfg, ls[j], a, e) {
            lemma_lone_call_got(h, cfg, run, units, ls, m, c, j, x, e, a, k);
        } else {
            let last = lemma_last_from(log, k);
            assert(last_got(log, last));
            lemma_read_call(h, cfg, run, units, ls, m, c, j, x, e, a, last);
        }
    }
}

/// The slot before that datagram: TLS and loss recovery as the acts until then give them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram,
        unit_ok(run[m], units[m], run[m + 1]),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        run[m].slots.contains_key(c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None,
    ensures
        lone_before(h, cfg, ls[j], whole_of(run, units, m)[j], run[m].slots[c], units[m]->Datagram_now, x),

{
    hide(server_ok_run);
    lemma_lone_slots(h, cfg, run, units, m, c);
    reveal(lone_before);
    let n = units.len() as int;
    let (l, f0, p) = (ls[j], whole_of(run, units, m)[j], run[m].slots[c].q);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_stayed_at(h, cfg, run, units, ls, m, n, j, x);
    lemma_read_counts(h, cfg, run, units, ls, m, c, x);
    lemma_cfg_upto(h, cfg, run, units, m);
    assert(p.tls.cfg == cfg.chains && p.tls.tp == l.tp && ran_ok(p.log, p.tls) && tls(h, cfg, l, f0) == tls_fold(cfg.chains, l.tp, p.log)) by {
        reveal(viewed_tls);
        lemma_viewed(h, cfg, run, units, ls, m, c, j, x);
    }
}

/// A datagram the slot took in came from the client's address, if the life stayed at one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_went_from(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, x: Addr)
    requires
        u is Datagram,
        hears(old, u, new, c),
        went_on(h, old, u, new, w, w2),
        w.who.contains_key(c) && w.who[c] == j,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, j, x),
    ensures
        u->Datagram_from == x,
{
    lemma_unit_rec(h, old, u, new, w, w2, c);
    lemma_from_home(h, old, u, new, w, w2, c, j, x);
}

/// ... of unit `m` of the run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram,
        hears(run[m], units[m], run[m + 1], c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        units[m]->Datagram_from == x,
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_went_on(h, cfg, run, units, m);
    lemma_led_heard(h, cfg, run, units, m + 1);
    assert(0 <= j < led_of(run, units, m + 1).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, m);
        lemma_led_lens(h, cfg, run, units, m, m + 1);
        reveal(world_ok);
    }
    lemma_stayed_at(h, cfg, run, units, ls, m + 1, n, j, x);
    lemma_went_from(h, run[m], units[m], run[m + 1], led_of(run, units, m).0, led_of(run, units, m + 1).0, c, j, x);
}

/// What the run keeps of the slot's connection on both sides of that datagram.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_slots(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram,
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let o = run[m].slots[c].q.h3s.conn;
            &&& o.rs is Some && o.now <= units[m]->Datagram_now && o.ld.now_state().clock <= units[m]->Datagram_now
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    lemma_went_on(h, cfg, run, units, m);
    lemma_unit_rec(h, old, u, new, led_of(run, units, m).0, led_of(run, units, m + 1).0, c);
}

/// What `lemma_lone_full` asks of the slot before that datagram.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_pre(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram,
        unit_ok(run[m], units[m], run[m + 1]),
        hears(run[m], units[m], run[m + 1], c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None,
    ensures
        lone_before(h, cfg, ls[j], whole_of(run, units, m)[j], run[m].slots[c], units[m]->Datagram_now, x),
        units[m]->Datagram_from == x,
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_lone_from(h, cfg, run, units, ls, m, c, j, x);
    lemma_lone_before(h, cfg, run, units, ls, m, c, j, x);
}

/// The view's failure is the slot's log's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        viewed_tls(h, cfg, run, units, ls, k, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, k)[j]).2 is Some,
    ensures
        tls_fold(cfg.chains, ls[j].tp, run[k].slots[c].q.log).2 is Some,
{
    hide(tls);
    reveal(viewed_tls);
}

/// The call put packets in the log and the last of them has us retire nothing.
#[verifier::opaque]
pub(crate) open spec fn one_kept(o: Seq<TlsCall>, log: Seq<TlsCall>, k: int) -> bool {
    &&& o.len() <= k < log.len() && log[k] is Got
    &&& log.take(o.len() as int) == o
    &&& forall|i: int, f: int| o.len() <= i < log.len() && log[i] is Got && last_got(log, i) && 0 <= f < log[i]->Got_p.frames.len()
        ==> !quic::conn::retires(#[trigger] log[i]->Got_p.frames[f])
}

/// No packet of the log comes after the one at `i`.
pub(crate) open spec fn last_got(log: Seq<TlsCall>, i: int) -> bool {
    forall|v: int| i < v < log.len() ==> !((#[trigger] log[v]) is Got)
}

/// The call put packets in the log and none has us retire anything, as their acts say.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_one_kept(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, o: Seq<TlsCall>, log: Seq<TlsCall>, at: int, r: int, m: nat, v: int, k: int)
    requires
        spread(f0, f1, log_acts(log, o.len() as int, log.len() as int, at, r, m) + ss),
        o.len() <= k < log.len() && log[k] is Got,
        log.take(o.len() as int) == o,
        said_only(ss),
        mild_but(f0, f1, v),
        f0.len() <= v < f1.len(),
        f1[v] is Opened,
        forall|f: int| 0 <= f < f1[v]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] f1[v]->Opened_p.frames[f]),
    ensures
        one_kept(o, log, k),
{
    reveal(mild_but);
    reveal(one_kept);
    let n = o.len() as int;
    assert forall|i: int, f: int| n <= i < log.len() && log[i] is Got && last_got(log, i) && 0 <= f < log[i]->Got_p.frames.len()
        implies !quic::conn::retires(#[trigger] log[i]->Got_p.frames[f]) by {
        let w = lemma_call_act(f0, f1, ss, log, n, at, r, m, i);
        if w != v {
            assert(mild(f1[w]));
            assert(mild_frames(log[i]->Got_p.frames));
        }
    }
}

/// The last packet processed retires nothing.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c),
        one_kept(run[m].slots[c].q.log, run[m + 1].slots[c].q.log, k),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    reveal(one_kept);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    crate::client_reset::lemma_view_told(h, cfg, run, units, m, c);
    crate::client_reset::lemma_view_told(h, cfg, run, units, m + 1, c);
    assert(quictls::api_spec::qs_link::pkts_told(p) && quictls::api_spec::qs_link::pkts_told(q)) by {
        reveal(crate::client_reset::life_like);
    }
    let last = lemma_last_from(q.log, k);
    assert(q.log.take(p.log.len() as int) == p.log);
    lemma_last_got(p.log, q.log, last);
    assert(last_got(q.log, last));
    assert(quictls::api_spec::qs_link::rx_pkts(p.h3s.conn) == got_pkts(p.log) && quictls::api_spec::qs_link::rx_pkts(q.h3s.conn) == got_pkts(q.log)) by {
        reveal(quictls::api_spec::qs_link::pkts_told);
    }
    let i = q.h3s.conn.rx_log.len() - 1;
    if q.h3s.conn.rx_log.len() > p.h3s.conn.rx_log.len() {
        assert(got_pkts(q.log)[i] == q.h3s.conn.rx_log.last().p);
        assert(q.h3s.conn.rx_log.last().p == q.log[last]->Got_p);
    }
}

/// The last packet, there being one at `k`.
pub(crate) proof fn lemma_last_from(log: Seq<TlsCall>, k: int) -> (i: int)
    requires
        0 <= k < log.len(),
        log[k] is Got,
    ensures
        k <= i < log.len() && log[i] is Got,
        forall|v: int| i < v < log.len() ==> !((#[trigger] log[v]) is Got),
    decreases log.len() - k,
{
    if exists|v: int| k < v < log.len() && (#[trigger] log[v]) is Got {
        let v = choose|v: int| k < v < log.len() && (#[trigger] log[v]) is Got;
        lemma_last_from(log, v)
    } else {
        k
    }
}

} // verus!
