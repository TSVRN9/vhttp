//! `gone_tls`'s end whose last packet may have acknowledged: the one packet of its datagram. A module of its own, for the rlimit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::gone_tls_fed::lemma_no_fed;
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
use crate::gone_lone::{lone_before, only_got};
use quic::api_spec::conn_api::SpecPathRtt;
use quictls::api_spec::qs_view::SpecRand;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use tls::flight::SpecTlsEvent;
use crate::gone_tls::*;
use crate::gone_tls::mild;

verus! {

/// The datagram of unit `u`, which heard the connection of slot `c` and ended it for TLS.
pub(crate) proof fn lemma_lone_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
        hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        !quictls::qsg::cuts::app_from(new.slots[c].q.log, old.slots[c].q.log.len() as int),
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
            quictls::qsg::cuts::lemma_pump_app(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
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

/// The call's opened acts but the one at `v` are mild.
#[verifier::opaque]
pub(crate) open spec fn mild_but(f0: Seq<Act>, f1: Seq<Act>, v: int) -> bool {
    forall|w: int| f0.len() <= w < f1.len() && w != v ==> mild(#[trigger] f1[w])
}

/// The call's first packet, at `k`, where `lone_last` holds: it is the packet that speaks of, or all the call's packets are mild.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_one(h: Seq<Ev>, a: Seq<Act>, e: int, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>,
    n: int, at: int, r: int, m: nat, k: int) -> (j: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len(),
        log[k] is Got,
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Got),
        said_only(ss),
        crate::gone_lone::lone_last(h, a, e),
        agree(f1, a),
        f0.len() <= e <= f1.len(),
    ensures
        ({
            let v = f0.len() + log_acts(log, n, k, at, r, m).len();
            &&& f0.len() <= v < f1.len() && v < a.len()
            &&& f1[v as int] is Opened && f1[v as int]->Opened_p == log[k]->Got_p
            &&& mild_but(f0, f1, v as int)
            &&& v == j || mild(f1[v as int])
            &&& v == j ==> v < e && !(log[k]->Got_p.kind is OneRtt) && forall|f: int|
                0 <= f < log[k]->Got_p.frames.len() ==> !quic::conn::retires(#[trigger] log[k]->Got_p.frames[f])
        }),
{
    reveal(said_only);
    reveal(crate::gone_lone::lone_last);
    let j = choose|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| j < i < a.len() ==> mild(#[trigger] a[i]))
        && (forall|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened ==> a[i]->Opened_at != a[j]->Opened_at)
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened) && !(a[j]->Opened_p.kind is OneRtt)
        && (forall|f: int| 0 <= f < a[j]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] a[j]->Opened_p.frames[f]));
    let v = f0.len() + log_acts(log, n, k, at, r, m).len();
    lemma_call_act(f0, f1, ss, log, n, at, r, m, k);
    lemma_first_at(a, f0, f1, ss, log, n, at, r, m, k, j);
    lemma_rest_mild(a, f0, f1, ss, log, n, at, r, m, k, j);
    reveal(agree);
    j
}

/// The act of the packet at `i`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_call_act(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, i: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= i < log.len(),
        log[i] is Got,
        forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened) && !is_rec(ss[v]),
    ensures
        ({
            let v = f0.len() + log_acts(log, n, i, at, r, m).len();
            &&& v < f1.len()
            &&& f1[v as int] is Opened && f1[v as int]->Opened_at == at && f1[v as int]->Opened_p == log[i]->Got_p
        }),
{
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    let nw = ys + ss;
    lemma_log_plain(log, n, log.len() as int, at, r, m);
    assert forall|t: int| 0 <= t < nw.len() implies !is_rec(#[trigger] nw[t]) by {
        if t >= ys.len() {
            assert(nw[t] == ss[t - ys.len()]);
        }
    }
    crate::gone_lone::lemma_put_len(f0, nw);
    let t = log_acts(log, n, i, at, r, m).len() as int;
    assert(kept(log[i]));
    crate::gone_lone::lemma_log_pos(log, n, log.len() as int, at, r, m, i);
    assert(nw[t] == ys[t]);
    let q = crate::gone_lone::lemma_put_at(f0, nw, t);
}

/// Every opened act of the call is of one of its packets.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_act_got(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, w: int) -> (i: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= log.len(),
        forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened) && !is_rec(ss[v]),
        f0.len() <= w < f1.len(),
        f1[w] is Opened,
    ensures
        n <= i < log.len() && log[i] is Got,
        w == f0.len() + log_acts(log, n, i, at, r, m).len(),
        f1[w]->Opened_at == at && f1[w]->Opened_p == log[i]->Got_p,
{
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    let nw = ys + ss;
    lemma_log_plain(log, n, log.len() as int, at, r, m);
    assert forall|t: int| 0 <= t < nw.len() implies !is_rec(#[trigger] nw[t]) by {
        if t >= ys.len() {
            assert(nw[t] == ss[t - ys.len()]);
        }
    }
    crate::gone_lone::lemma_put_len(f0, nw);
    let t = w - f0.len();
    let q = crate::gone_lone::lemma_put_at(f0, nw, t);
    assert(nw[t] is Opened);
    assert(t < ys.len()) by {
        if t >= ys.len() {
            assert(nw[t] == ss[t - ys.len()]);
        }
    }
    assert(nw[t] == ys[t]);
    let i = crate::gone_lone::lemma_log_got(log, n, log.len() as int, at, r, m, t);
    lemma_call_act(f0, f1, ss, log, n, at, r, m, i);
    i
}

/// The call's first packet does not come before the one `lone_last` speaks of.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_at(a: Seq<Act>, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, k: int, j: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len(),
        log[k] is Got,
        forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened) && !is_rec(ss[v]),
        agree(f1, a),
        0 <= j < f1.len() && j < a.len() && a[j] is Opened,
        forall|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened ==> a[i]->Opened_at != a[j]->Opened_at,
    ensures
        ({
            let v = f0.len() + log_acts(log, n, k, at, r, m).len();
            &&& v < a.len() && a[v as int] == f1[v as int]
            &&& f1[v as int] is Opened
            &&& j <= v || f0.len() > j
        }),
{
    lemma_call_act(f0, f1, ss, log, n, at, r, m, k);
    reveal(agree);
    let v = f0.len() + log_acts(log, n, k, at, r, m).len();
    assert(a[v as int] == f1[v as int]);
    if v < j && f0.len() <= j {
        assert(a[j] == f1[j]) by {
            assert(j < a.len());
        }
        let i = lemma_act_got(f0, f1, ss, log, n, at, r, m, j);
        assert(a[v as int]->Opened_at == a[j]->Opened_at);
        assert(false);
    }
}

/// ... and every other packet of the call comes after that one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rest_mild(a: Seq<Act>, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, k: int, j: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len(),
        log[k] is Got,
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Got),
        forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened) && !is_rec(ss[v]),
        agree(f1, a),
        0 <= j < f1.len() && j < a.len() && a[j] is Opened,
        forall|i: int| j < i < a.len() ==> mild(#[trigger] a[i]),
        ({
            let v = f0.len() + log_acts(log, n, k, at, r, m).len();
            j <= v || f0.len() > j
        }),
    ensures
        ({
            let v = f0.len() + log_acts(log, n, k, at, r, m).len();
            &&& mild_but(f0, f1, v as int)
            &&& v != j ==> mild(f1[v as int])
        }),
{
    reveal(mild_but);
    lemma_call_act(f0, f1, ss, log, n, at, r, m, k);
    let v = f0.len() + log_acts(log, n, k, at, r, m).len();
    assert forall|w: int| f0.len() <= w < f1.len() && (w != v || v != j) implies mild(#[trigger] f1[w]) by {
        if f1[w] is Opened {
            let i = lemma_act_got(f0, f1, ss, log, n, at, r, m, w);
            if i < k {
                assert(false);
            }
            if k < i {
                crate::gone_lone::lemma_log_pos(log, n, i, at, r, m, k);
            }
            assert(v <= w);
            reveal(agree);
            assert(a[w] == f1[w]);
            assert(j < w);
        }
    }
}

/// No act of a log is loss recovery's.
pub(crate) proof fn lemma_log_plain(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n && k <= log.len(),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> !is_rec(#[trigger] log_acts(log, n, k, at, r, m)[v]),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_plain(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k - 1, at, r, m);
        let ys = log_acts(log, n, k, at, r, m);
        assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
        assert(!kept(log[k - 1]) ==> ys == xs);
        assert forall|v: int| 0 <= v < ys.len() implies !is_rec(#[trigger] ys[v]) by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            } else {
                assert(kept(log[k - 1]));
            }
        }
    }
}

/// Nothing stands before that packet: no entry kept since the call began, TLS not fed, and nothing refused before TLS failed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>,
    n: int, at: int, r: int, m: nat, k: int, j: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len() && log[k] is Got,
        said_only(ss),
        only_got(log, n, k),
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Fed),
        agree(f1, a),
        tls_failed_at(h, cfg, l, a, e),
        f0.len() <= j < e && j < a.len(),
        j == f0.len() + log_acts(log, n, k, at, r, m).len(),
        e <= f1.len(),
    ensures
        j == f0.len(),
{
    assert forall|v: int| 0 <= v < ss.len() implies !is_rec(#[trigger] ss[v]) by {
        reveal(said_only);
    }
    reveal(only_got);
    reveal(agree);
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    let nw = ys + ss;
    let k0 = f0.len() as int;
    if exists|i: int| n <= i < k && kept(#[trigger] log[i]) {
        let i = choose|i: int| n <= i < k && kept(#[trigger] log[i]);
        lemma_log_plain(log, n, log.len() as int, at, r, m);
        assert forall|t: int| 0 <= t < nw.len() implies !is_rec(#[trigger] nw[t]) by {
            if t >= ys.len() {
                assert(nw[t] == ss[t - ys.len()]);
            }
        }
        let t = log_acts(log, n, i, at, r, m).len() as int;
        crate::gone_lone::lemma_log_pos(log, n, log.len() as int, at, r, m, i);
        crate::gone_lone::lemma_log_pos(log, n, k, at, r, m, i);
        assert(nw[t] == ys[t]);
        let q1 = crate::gone_lone::lemma_put_at(f0, nw, t);
        assert(log[i] is Bad);
        assert(f1[k0 + t] is Refused);
        let b = a.take(k0 + t + 1);
        assert(b[k0 + t] == f1[k0 + t]);
        assert(must_end(h, cfg, l, b));
        assert(ending(h, cfg, l, b));
        assert(false);
    } else {
        crate::gone_lone::lemma_log_none(log, n, k, at, r, m);
    }
}

proof fn lemma_not_app(log: Seq<TlsCall>, n: int, k: int)
    requires
        n <= k,
        k < log.len(),
        log[k] is Got,
        !(log[k]->Got_p.kind is OneRtt),
    ensures
        !quictls::qsg::cuts::app_from(log, n),
{
    reveal(quictls::qsg::cuts::app_from);
}

/// What `lemma_lone_one` says of the first packet where it is the one `lone_last` speaks of, its act at `v`.
#[verifier::opaque]
pub(crate) open spec fn one_pkt(f0: Seq<Act>, f1: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, k: int, v: int, e: int, al: int) -> bool {
    &&& f0.len() <= v < e && v < al
    &&& v == f0.len() + log_acts(log, n, k, at, r, m).len()
    &&& f1[v] is Opened && f1[v]->Opened_p == log[k]->Got_p
    &&& !(log[k]->Got_p.kind is OneRtt)
    &&& mild_but(f0, f1, v)
    &&& only_got(log, n, k)
    &&& forall|f: int| 0 <= f < log[k]->Got_p.frames.len() ==> !quic::conn::retires(#[trigger] log[k]->Got_p.frames[f])
}

/// TLS was fed nothing from `n` to `k`.
#[verifier::opaque]
pub(crate) open spec fn unfed_till(log: Seq<TlsCall>, n: int, k: int) -> bool {
    forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Fed)
}

/// The log's packets are mild where each of the call's opened acts is.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_gots_mild(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, v: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= log.len(),
        said_only(ss),
        mild_but(f0, f1, v),
        0 <= v < f1.len(),
        mild(f1[v]),
    ensures
        mild_gots(log, n),
{
    reveal(said_only);
    reveal(mild_but);
    reveal(mild_gots);
    assert forall|i: int| n <= i < log.len() && (#[trigger] log[i]) is Got implies mild_frames(log[i]->Got_p.frames) by {
        lemma_call_act(f0, f1, ss, log, n, at, r, m, i);
        let w = f0.len() + log_acts(log, n, i, at, r, m).len();
        assert(mild(f1[w as int]));
    }
}

/// ... and after the first where each but the first act is.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_got_first(f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, k: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len(),
        log[k] is Got,
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Got),
        said_only(ss),
        mild_but(f0, f1, (f0.len() + log_acts(log, n, k, at, r, m).len()) as int),
    ensures
        only_got(log, n, k),
{
    reveal(said_only);
    reveal(mild_but);
    reveal(only_got);
    assert forall|i: int| k < i < log.len() && (#[trigger] log[i]) is Got implies mild_frames(log[i]->Got_p.frames) by {
        lemma_call_act(f0, f1, ss, log, n, at, r, m, i);
        assert(kept(log[k]));
        crate::gone_lone::lemma_log_pos(log, n, i, at, r, m, k);
        let w = f0.len() + log_acts(log, n, i, at, r, m).len();
        assert(mild(f1[w as int]));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_one_mid(h: Seq<Ev>, a: Seq<Act>, e: int, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>,
    n: int, at: int, r: int, m: nat, k: int) -> (v: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= k < log.len(),
        log[k] is Got,
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Got),
        said_only(ss),
        crate::gone_lone::lone_last(h, a, e),
        agree(f1, a),
        f0.len() <= e <= f1.len(),
    ensures
        mild_gots(log, n) || (one_pkt(f0, f1, log, n, at, r, m, k, v, e, a.len() as int) && !quictls::qsg::cuts::app_from(log, n)
            && !(log[k]->Got_p.kind is OneRtt)),
{
    let j = lemma_lone_one(h, a, e, f0, f1, ss, log, n, at, r, m, k);
    let v = (f0.len() + log_acts(log, n, k, at, r, m).len()) as int;
    if v == j && !mild(f1[v]) {
        lemma_got_first(f0, f1, ss, log, n, at, r, m, k);
        lemma_not_app(log, n, k);
        reveal(one_pkt);
    } else if mild(f1[v]) {
        lemma_gots_mild(f0, f1, ss, log, n, at, r, m, v);
    } else {
        assert(false);
    }
    v
}

/// The one packet is the first act of the call, and so what the acts read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_one_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>,
    n: int, at: int, r: int, m: nat, k: int, v: int)
    requires
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n,
        n <= k,
        k < log.len(),
        log[k] is Got,
        said_only(ss),
        unfed_till(log, n, k),
        agree(f1, a),
        tls_failed_at(h, cfg, l, a, e),
        e <= f1.len(),
        one_pkt(f0, f1, log, n, at, r, m, k, v, e, a.len() as int),
    ensures
        v == f0.len(),
        0 <= v < f1.len(),
        f1[v] is Opened && f1[v]->Opened_p == log[k]->Got_p,
        f0.is_prefix_of(f1),
        only_got(log, n, k),
        forall|f: int| 0 <= f < log[k]->Got_p.frames.len() ==> !quic::conn::retires(#[trigger] log[k]->Got_p.frames[f]),
        mild_but(f0, f1, v),
        f0.len() < e,
{
    reveal(one_pkt);
    reveal(unfed_till);
    lemma_lone_first(h, cfg, l, a, e, f0, f1, ss, log, n, at, r, m, k, v);
    assert(f0.is_prefix_of(f1)) by {
        lemma_put_prefix(f0, log_acts(log, n, log.len() as int, at, r, m) + ss);
    }
}

/// The call's one packet, from its acts and the unit alone.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_one_packet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, x: Addr, e: int, a: Seq<Act>,
    l: Life, f0: Seq<Act>, f1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, n: int, at: int, r: int, cnt: nat, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c),
        hears(run[m], units[m], run[m + 1], c),
        unit_ok(run[m], units[m], run[m + 1]),
        units[m] is Datagram || units[m] is Pump,
        log == run[m + 1].slots[c].q.log,
        n == run[m].slots[c].q.log.len(),
        log.take(n) == run[m].slots[c].q.log,
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, cnt) + ss),
        0 <= n,
        n <= k,
        k < log.len(),
        log[k] is Got,
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Got),
        said_only(ss),
        crate::gone_lone::lone_last(h, a, e),
        tls_failed_at(h, cfg, l, a, e),
        agree(f1, a),
        homebody(h, f1, x),
        f0.len() <= e,
        e <= f1.len(),
    ensures
        mild_gots(log, n) || ({
            let v = f0.len() as int;
            &&& only_got(log, n, k)
            &&& !(log[k]->Got_p.kind is OneRtt)
            &&& 0 <= v < f1.len()
            &&& f1[v] is Opened && f1[v]->Opened_p == log[k]->Got_p
            &&& f0.is_prefix_of(f1)
            &&& !quictls::qsg::cuts::app_from(log, n)
            &&& !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn)
            &&& same_est(rtt(h, cfg, l, f1.take(e), x), rtt_acked(h, cfg, l, f0, f1[v], f1[v]->Opened_p.frames.len() as int, x))
        }),
{
    let v = lemma_one_mid(h, a, e, f0, f1, ss, log, n, at, r, cnt, k);
    if !mild_gots(log, n) {
        lemma_no_fed(run, units, m, c, n, k);
        lemma_one_of(h, cfg, l, a, e, f0, f1, ss, log, n, at, r, cnt, k, v);
        lemma_lone_acts(h, cfg, l, f0, f1, e, x);
        lemma_one_kept(run[m].slots[c].q.log, log, n, k);
        lemma_lone_kept(h, cfg, run, units, m, c, k);
    }
}

/// The one packet of that datagram: it is the call's first act, and what it does.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_got_packet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        hears(run[m], units[m], run[m + 1], c),
        unit_ok(run[m], units[m], run[m + 1]),
        units[m] is Datagram || units[m] is Pump,
        !(units[m] is Observe),
        crate::gone_lone::lone_last(h, a, e),
        tls_failed_at(h, cfg, ls[j], a, e),
        agree(whole_of(run, units, m + 1)[j], a),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e,
        run[m].slots[c].q.log.len() <= k,
        k < run[m + 1].slots[c].q.log.len(),
        run[m + 1].slots[c].q.log[k] is Got,
        forall|i: int| run[m].slots[c].q.log.len() <= i < k ==> !((#[trigger] run[m + 1].slots[c].q.log[i]) is Got),
    ensures
        mild_gots(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int) || ({
            let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
            let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            let v = f0.len() as int;
            &&& only_got(q.log, p.log.len() as int, k)
            &&& !(q.log[k]->Got_p.kind is OneRtt)
            &&& 0 <= v < f1.len()
            &&& f1[v] is Opened && f1[v]->Opened_p == q.log[k]->Got_p
            &&& f0.is_prefix_of(f1)
            &&& !quictls::qsg::cuts::app_from(q.log, p.log.len() as int)
            &&& !quictls::resets::last_retires(p.h3s.conn, q.h3s.conn)
            &&& same_est(rtt(h, cfg, ls[j], f1.take(e), x), rtt_acked(h, cfg, ls[j], f0, f1[v], f1[v]->Opened_p.frames.len() as int, x))
        }),
{
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let n = p.log.len() as int;
    assert(0 <= n);
    assert(n <= k);
    assert(k < q.log.len());
    assert(q.log[k] is Got);
    assert(f0.len() <= e);
    assert(e <= f1.len());
    let (r1, at, r) = lemma_unit_step(h, cfg, run, units, m, c, j);
    let cnt = led_of(run, units, m).0.ls[j].acts.len();
    lemma_call_log(p, q, run[m].last_now);
    lemma_one_packet(h, cfg, run, units, m, c, x, e, a, ls[j], f0, f1, r1, q.log, n, at, r, cnt, k);

}

/// The slot's estimate after the datagram, and the acts' once TLS failed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, f0: Seq<Act>, f1: Seq<Act>, n: SpecSlot, e: int, x: Addr)
    requires
        0 <= f0.len() < f1.len(),
        lone_done(h, cfg, l, f0, f1[f0.len() as int], n, x),
        same_est(rtt(h, cfg, l, f1.take(e), x), rtt_acked(h, cfg, l, f0, f1[f0.len() as int], f1[f0.len() as int]->Opened_p.frames.len() as int, x)),
    ensures
        same_est(n.q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, l, f1.take(e), x)),
{
    hide(rtt);
    hide(rtt_acked);
    reveal(lone_done);
}

/// The call that took the one packet: it is the first of the call's acts, and the round trip after it is that of the server.
/// ... where the datagram had a packet of its own.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_call_got(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe),
        units[m] is Datagram || units[m] is Pump,
        tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None,
        hears(run[m], units[m], run[m + 1], c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        crate::gone_lone::lone_last(h, a, e),
        tls_failed_at(h, cfg, ls[j], a, e),
        agree(whole_of(run, units, m + 1)[j], a),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e,
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        run[m].slots[c].q.log.len() <= k,
        k < run[m + 1].slots[c].q.log.len(),
        run[m + 1].slots[c].q.log[k] is Got,
        forall|i: int| run[m].slots[c].q.log.len() <= i < k ==> !((#[trigger] run[m + 1].slots[c].q.log[i]) is Got),
    ensures
        mild_gots(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int) || !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        mild_gots(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int)
            || same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    lemma_got_packet(h, cfg, run, units, ls, m, c, j, x, e, a, k);
    let v = f0.len() as int;
    if !mild_gots(q.log, p.log.len() as int) {
        lemma_lone_unit(run[m], units[m], run[m + 1], c);
        lemma_lone_heard(h, cfg, run, units, ls, m, c, j, x, k, v);
        lemma_lone_close(h, cfg, l, f0, f1, run[m + 1].slots[c], e, x);
    }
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
    hide(put_all);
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
        f1 == put_all(f0, log_acts(log, n, log.len() as int, at, r, m) + ss),
        0 <= n <= log.len(),
        said_only(ss),
        mild_gots(log, n),
    ensures
        f0.is_prefix_of(f1) && mild_from(f1, f0.len() as int),
        quictls::qsg::tls_rtt::quiet_from(log, n),
{
    reveal(said_only);
    reveal(mild_gots);
    lemma_put_prefix(f0, log_acts(log, n, log.len() as int, at, r, m) + ss);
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
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        !(units[m] is Observe),
        est_before(h, cfg, ls[j], whole_of(run, units, m)[j], run[m].slots[c], x),
        hears(run[m], units[m], run[m + 1], c),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e,
        mild_gots(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    hide(server_ok_run);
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

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe),
        units[m] is Datagram || units[m] is Pump,
        est_before(h, cfg, ls[j], whole_of(run, units, m)[j], run[m].slots[c], x),
        tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None,
        hears(run[m], units[m], run[m + 1], c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        crate::gone_lone::lone_last(h, a, e),
        tls_failed_at(h, cfg, ls[j], a, e),
        agree(whole_of(run, units, m + 1)[j], a),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e,
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    hide(crate::theorem::run_ok);
    let n = run[m].slots[c].q.log.len() as int;
    let log = run[m + 1].slots[c].q.log;
    if exists|k: int| n <= k < log.len() && (#[trigger] log[k]) is Got {
        let k = choose|k: int| n <= k < log.len() && (#[trigger] log[k]) is Got;
        let first = lemma_first_got(log, n, k);
        lemma_lone_call_got(h, cfg, run, units, ls, m, c, j, x, e, a, first);
        if mild_gots(log, n) {
            lemma_lone_call_none(h, cfg, run, units, ls, m, c, j, x, e, a);
        }
    } else {
        assert(mild_gots(log, n)) by {
            reveal(mild_gots);
        }
        lemma_lone_call_none(h, cfg, run, units, ls, m, c, j, x, e, a);
    }
}

/// The first packet from `n`, there being one at `k`.
pub(crate) proof fn lemma_first_got(log: Seq<TlsCall>, n: int, k: int) -> (i: int)
    requires
        0 <= n <= k < log.len(),
        log[k] is Got,
    ensures
        n <= i <= k && log[i] is Got,
        forall|v: int| n <= v < i ==> !((#[trigger] log[v]) is Got),
    decreases k - n,
{
    if exists|v: int| n <= v < k && (#[trigger] log[v]) is Got {
        let v = choose|v: int| n <= v < k && (#[trigger] log[v]) is Got;
        lemma_first_got(log, n, v)
    } else {
        k
    }
}

/// With nothing but that packet's own, and what says nothing of the round trip, after the acts before it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, f0: Seq<Act>, f1: Seq<Act>, e: int, x: Addr)
    requires
        f0.is_prefix_of(f1),
        homebody(h, f1, x),
        f0.len() < e <= f1.len(),
        f1[f0.len() as int] is Opened,
        mild_but(f0, f1, f0.len() as int),
    ensures
        same_est(rtt(h, cfg, l, f1.take(e), x), rtt_acked(h, cfg, l, f0, f1[f0.len() as int], f1[f0.len() as int]->Opened_p.frames.len() as int, x)),
{
    let b = f1.take(e);
    let k0 = f0.len() as int;
    lemma_home_take(h, b, f1, x);
    assert(mild_from(b, k0 + 1)) by {
        reveal(mild_but);
        assert forall|v: int| k0 + 1 <= v < b.len() implies mild(#[trigger] b[v]) by {
            assert(b[v] == f1[v] && mild(f1[v]));
        }
    }
    lemma_mild_rtt(h, cfg, l, b, k0 + 1, x);
    let d = b.take(k0 + 1);
    assert(d.drop_last() =~= f0);
    assert(d.last() == f1[k0]);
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

/// An act of a client that stayed at one address.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_home_one(h: Seq<Ev>, f: Seq<Act>, v: int, x: Addr)
    requires
        homebody(h, f, x),
        0 <= v < f.len(),
    ensures
        home_act(h, f[v], x),
{
    reveal(homebody);
}

/// What `lemma_lone_rtt` asks of the slot before that datagram.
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
    hide(tls_fold);
    reveal(viewed_tls);
}

/// The slot's estimate is the acts' with that packet's ACKs.
#[verifier::opaque]
pub(crate) open spec fn lone_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, y: Act, n: SpecSlot, x: Addr) -> bool {
    same_est(n.q.h3s.conn.ld.now_state().v.rtt[0], rtt_acked(h, cfg, l, f, y, y->Opened_p.frames.len() as int, x))
}

pub(crate) proof fn lemma_lone_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, y: Act, n: SpecSlot, x: Addr)
    requires
        n.q.h3s.conn.ld.now_state().v.rtt[0] == rtt_acked(h, cfg, l, f, y, y->Opened_p.frames.len() as int, x),
    ensures
        lone_done(h, cfg, l, f, y, n, x),
{
    hide(rtt_acked);
    reveal(lone_done);
}

/// What the server made of it: `lemma_lone_rtt`, from the run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, k: int,
    v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram,
        quic::conn::conn_ld_ok(run[m + 1].slots[c].q.h3s.conn),
        run[m].slots.contains_key(c),
        delivered(run[m], c, units[m]->Datagram_d, units[m]->Datagram_from, units[m]->Datagram_now, units[m]->Datagram_rnd, run[m + 1]),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        unit_ok(run[m], units[m], run[m + 1]),
        hears(run[m], units[m], run[m + 1], c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None,
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        only_got(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int, k),
        !(run[m + 1].slots[c].q.log[k]->Got_p.kind is OneRtt),
        0 <= v < whole_of(run, units, m + 1)[j].len(),
        whole_of(run, units, m + 1)[j][v] is Opened && whole_of(run, units, m + 1)[j][v]->Opened_p == run[m + 1].slots[c].q.log[k]->Got_p,
    ensures
        v == whole_of(run, units, m)[j].len() ==> lone_done(h, cfg, ls[j], whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j][v],
            run[m + 1].slots[c], x),

{
    hide(server_ok_run);
    hide(run_ok);
    hide(rtt);
    hide(rtt_acked);
    hide(tls);
    hide(tls_fold);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let y = f1[v];
    if v == f0.len() {
        lemma_lone_pre(h, cfg, run, units, ls, m, c, j, x);
        lemma_home_one(h, f1, v, x);
        lemma_lone_over(h, cfg, run, units, ls, m + 1, c, j);
        crate::gone_lone::lemma_lone_rtt(h, cfg, l, f0, y, old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new, x, k);
        lemma_lone_done(h, cfg, l, f0, y, new.slots[c], x);
    }
}

/// The call put packets in the log, the one at `k` among them, and none has us retire anything.
#[verifier::opaque]
pub(crate) open spec fn one_kept(o: Seq<TlsCall>, log: Seq<TlsCall>, k: int) -> bool {
    &&& o.len() <= k < log.len() && log[k] is Got
    &&& log.take(o.len() as int) == o
    &&& forall|i: int, f: int| o.len() <= i < log.len() && log[i] is Got && 0 <= f < log[i]->Got_p.frames.len() ==> !quic::conn::retires(
        #[trigger] log[i]->Got_p.frames[f])
}

proof fn lemma_one_kept(o: Seq<TlsCall>, log: Seq<TlsCall>, n: int, k: int)
    requires
        n == o.len(),
        n <= k < log.len(),
        log[k] is Got,
        only_got(log, n, k),
        log.take(n) == o,
        forall|f: int| 0 <= f < log[k]->Got_p.frames.len() ==> !quic::conn::retires(#[trigger] log[k]->Got_p.frames[f]),
    ensures
        one_kept(o, log, k),
{
    reveal(crate::gone_lone::only_got);
    reveal(one_kept);
    assert forall|i: int, f: int| n <= i < log.len() && log[i] is Got && 0 <= f < log[i]->Got_p.frames.len() implies !quic::conn::retires(
        #[trigger] log[i]->Got_p.frames[f]) by {
        if i != k {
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
