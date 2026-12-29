//! `master::gone_ok` of a connection that ended for what TLS made of the client's bytes (a handshake that failed): it is kept for three
//! PTOs from then on (RFC 9000 §10.2). Such an end has no packet for its ground: the call that ran TLS may have taken packets after it, and
//! often it is the first datagram of all. What it needs is said of the acts (`closed_by_tls`): no packet had an ACK, a PATH_RESPONSE or a
//! frame that has us retire connection IDs, so the round trip was still the initial one (RFC 9002 §5.3), and the client's max_ack_delay is at
//! most the default.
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
use quictls::api_spec::qs_view::SpecRand;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use tls::flight::SpecTlsEvent;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The frames of such a packet: no ACK, no PATH_RESPONSE, and no NEW_CONNECTION_ID that retires.
pub open spec fn mild_frames(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is Ack) && !(fs[j] is PathResponse) && !quic::conn::retires(fs[j])
}

pub open spec fn mild(x: Act) -> bool {
    x matches Act::Opened { p, .. } ==> mild_frames(p.frames)
}

pub open spec fn mild_acts(a: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < a.len() ==> mild(#[trigger] a[v])
}

/// TLS failed within the first `e` of the acts `a`, nothing having ended the connection before; and the client's max_ack_delay, as far as
/// TLS had read it then, is at most the default.
pub open spec fn tls_failed_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    &&& 0 < e <= a.len() && tls(h, cfg, l, a.take(e)).2 is Some
    &&& forall|i: int| 0 <= i < e ==> !ending(h, cfg, l, #[trigger] a.take(i))
    &&& their_mad(tls(h, cfg, l, a.take(e)).1) <= 25_000
}

/// A handshake that failed ended the connection, and no other ground of a drop is there.
pub open spec fn closed_by_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& exists|e: int| #[trigger] tls_failed_at(h, cfg, l, a, e)
    &&& mild_acts(a)
    &&& !token_came(h, a, at) && !was_reset(a) && !asked_ever(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
}

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// With no ACK the round trip is the initial one.
proof fn lemma_mild_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        mild_acts(a),
    ensures
        rtt(h, cfg, l, a, x).smoothed == rtt_init().smoothed,
        rtt(h, cfg, l, a, x).var == rtt_init().var,
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        assert(mild_acts(q)) by {
            assert forall|v: int| 0 <= v < q.len() implies mild(#[trigger] q[v]) by {
                assert(q[v] == a[v]);
            }
        }
        lemma_mild_rtt(h, cfg, l, q, x);
        assert(mild(a[a.len() - 1]));
        if a.last() is Opened {
            lemma_mild_acked(h, cfg, l, q, a.last(), a.last()->Opened_p.frames.len() as int, x);
        }
    }
}

proof fn lemma_mild_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Addr)
    requires
        o is Opened && mild(o),
        rtt(h, cfg, l, q, x).smoothed == rtt_init().smoothed,
        rtt(h, cfg, l, q, x).var == rtt_init().var,
    ensures
        rtt_acked(h, cfg, l, q, o, n, x).smoothed == rtt_init().smoothed,
        rtt_acked(h, cfg, l, q, o, n, x).var == rtt_init().var,
    decreases n,
{
    let p = o->Opened_p;
    if !confirms(h, q.push(cut_to(o, n)), x) && 0 < n <= p.frames.len() {
        lemma_mild_acked(h, cfg, l, q, o, n - 1, x);
        assert(!(p.frames[n - 1] is Ack));
    }
}

/// Once TLS failed it reads no more.
proof fn lemma_stopped(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int)
    requires
        0 <= e <= a.len(),
        tls(h, cfg, l, a.take(e)).2 is Some,
    ensures
        tls(h, cfg, l, a) == tls(h, cfg, l, a.take(e)),
    decreases a.len(),
{
    if e < a.len() {
        let b = a.drop_last();
        assert(b.take(e) =~= a.take(e));
        lemma_stopped(h, cfg, l, b, e);
    } else {
        assert(a.take(e) =~= a);
    }
}

proof fn lemma_failed_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        tls(h, cfg, l, a).2 is Some,
    ensures
        ending(h, cfg, l, a),
{
    assert(must_end(h, cfg, l, a));
}

/// `end_at` tells of the first acts after which the connection was ending.
proof fn lemma_end_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
    requires
        0 < m <= a.len(),
        ending(h, cfg, l, a.take(m)),
        forall|i: int| 0 <= i < m ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a.take(m)) + ended_for(h, cfg, l, a.take(m), false)),
    decreases a.len(),
{
    let b = a.drop_last();
    if a.len() == m {
        assert(a.take(m) =~= a);
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_not_ended(h, cfg, l, b);
    } else {
        assert(b.take(m) =~= a.take(m));
        assert forall|i: int| 0 <= i < m implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_end_first(h, cfg, l, b, m);
    }
}

proof fn lemma_not_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, false) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_not_ended(h, cfg, l, b);
        assert(a.take(a.len() as int) =~= a);
    }
}

pub(crate) proof fn lemma_upto_low(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    ensures
        kept_upto(h, cfg, l, a, n, false) <= kept_for(h, cfg, l, a, false),
    decreases n,
{
    if n > 0 {
        lemma_upto_low(h, cfg, l, a, (n - 1) as nat);
    }
}

/// The period from the end that TLS made is over once three times `pto` have passed since a time no earlier than it, and `pto` is no
/// shorter than the initial round trip gives.
#[verifier::spinoff_prover]
proof fn lemma_tls_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int, x: Addr, t0: int, pto: int)
    requires
        tls_failed_at(h, cfg, l, a, e),
        mild_acts(a),
        homebody(h, a, x),
        a[0] is Opened || a[0] is Refused,
        time_of(h, a.take(e)) <= t0,
        pto >= rtt_base(rtt_init(), their_mad(tls(h, cfg, l, a.take(e)).1), PacketKind::OneRtt),
        t0 + 3 * pto <= time_of(h, a),
    ensures
        gone_ok(h, cfg, l, a),
{
    let b = a.take(e);
    lemma_failed_ends(h, cfg, l, b);
    assert(current_path(h, cfg, l, b) == x) by {
        assert(homebody(h, b, x)) by {
            lemma_home_take(h, b, a, x);
        }
        assert(b[0] == a[0]);
        lemma_home_path(h, cfg, l, b, x);
    }
    assert(mild_acts(b)) by {
        assert forall|v: int| 0 <= v < b.len() implies mild(#[trigger] b[v]) by {
            assert(b[v] == a[v]);
        }
    }
    lemma_mild_rtt(h, cfg, l, b, x);
    crate::gone_waited::lemma_three(h, cfg, l, b, x);
    assert(kept_for(h, cfg, l, b, false) <= 3 * pto);
    assert(ended_for(h, cfg, l, b, false) <= kept_for(h, cfg, l, b, false)) by {
        if b.last() is Opened {
            lemma_upto_low(h, cfg, l, b, b.last()->Opened_p.frames.len());
        }
    }
    lemma_end_first(h, cfg, l, a, e);
}

/// `Gone` is mild too.
pub(crate) proof fn lemma_mild_gone(a: Seq<Act>)
    requires
        a.len() > 0 && a.last() is Gone,
        mild_acts(a.drop_last()),
    ensures
        mild_acts(a),
{
    assert forall|v: int| 0 <= v < a.len() implies mild(#[trigger] a[v]) by {
        if v < a.len() - 1 {
            assert(a.drop_last()[v] == a[v]);
        }
    }
}

// =====================================================================================================================
// Acts and logs
// =====================================================================================================================

proof fn lemma_mild_strip(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        mild_acts(a),
    ensures
        mild_acts(b),
{
    assert forall|v: int| 0 <= v < b.len() implies mild(#[trigger] b[v]) by {
        if b[v] is Opened {
            let n = lemma_place(a, b, v);
            assert(mild(a[n]));
            assert(blank(a[n]) == blank(b[v]));
        }
    }
}

/// No packet that the log says was taken had such a frame.
spec fn mild_log(x: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames))
}

proof fn lemma_mild_norm(x: Seq<TlsCall>)
    ensures
        mild_log(norm(x)) <==> mild_log(x),
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        lemma_mild_norm(y);
        assert(x =~= y.push(x.last()));
        lemma_mild_push(y, x.last());
        if kept(x.last()) {
            lemma_mild_push(norm(y), plain(x.last(), seen_in(y, x.last())));
        }
    }
}

proof fn lemma_mild_push(x: Seq<TlsCall>, e: TlsCall)
    ensures
        mild_log(x.push(e)) <==> mild_log(x) && (e matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)),
{
    let y = x.push(e);
    assert(y[x.len() as int] == e);
    if mild_log(y) {
        assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)) by {
            assert(y[i] == x[i]);
        }
    }
}

/// The last packet that the log says was taken is one of its entries.
proof fn lemma_mild_pkts(x: Seq<TlsCall>)
    requires
        mild_log(x),
    ensures
        forall|i: int| 0 <= i < quictls::api_spec::qs_acts::got_pkts(x).len() ==> mild_frames((#[trigger] quictls::api_spec::qs_acts::got_pkts(x)[i]).frames),
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        assert(x =~= y.push(x.last()));
        lemma_mild_push(y, x.last());
        lemma_mild_pkts(y);
    }
}

/// A connection whose acts are such has such a log, and no packet had it retire anything.
proof fn lemma_mild_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, l, q.log),
        mild_acts(l.acts),
        quictls::api_spec::qs_link::pkts_told(q),
    ensures
        quictls::qsg::born_rtt::quiet_log(q.log),
        q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(q.h3s.conn.rx_log.last()),
{
    let r = raw(h, l.acts);
    assert(mild_log(r)) by {
        assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)) by {
            assert(mild(l.acts[i]));
        }
    }
    lemma_mild_norm(r);
    lemma_mild_norm(q.log);
    assert(norm(r) == norm(q.log)) by {
        reveal(told_by);
    }
    assert forall|i: int| 0 <= i < q.log.len() implies (#[trigger] q.log[i] matches TlsCall::Got { p, .. } ==> quictls::qsg::born_rtt::rtt_quiet(p.frames)) by {
        if q.log[i] is Got {
            assert(mild_frames(q.log[i]->Got_p.frames));
        }
    }
    let c = q.h3s.conn;
    if c.rx_log.len() > 0 {
        lemma_mild_pkts(q.log);
        let n = c.rx_log.len() - 1;
        assert(quictls::api_spec::qs_link::rx_pkts(c) == quictls::api_spec::qs_acts::got_pkts(q.log)) by {
            reveal(quictls::api_spec::qs_link::pkts_told);
        }
        assert(quictls::api_spec::qs_link::rx_pkts(c)[n] == c.rx_log.last().p);
        assert(mild_frames(c.rx_log.last().p.frames));
    }
}

// =====================================================================================================================
// The connection at a view
// =====================================================================================================================

/// The connection's parameters of the client are what TLS answered with in `ev`.
spec fn goes_by(q: SpecQuicServer, ev: Seq<SpecTlsEvent>) -> bool {
    q.h3s.conn.hs.peer_tp matches Some(p) ==> p@ == their_tp(ev)
}

proof fn lemma_goes_by(q: SpecQuicServer)
    requires
        quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls),
        ran_ok(q.log, q.tls),
    ensures
        goes_by(q, quictls::api_spec::qs_tls::answers(q.log)),
{
    hide(quic::tp::rfc_transport_params);
    crate::credit::lemma_params_same(quictls::api_spec::qs_tls::answers(q.log));
    assert(quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(ran_ok);
    }
}

/// ... so its max_ack_delay is no less than the one read, if that is at most the default.
proof fn lemma_mad(q: SpecQuicServer, ev: Seq<SpecTlsEvent>)
    requires
        goes_by(q, ev),
        their_mad(ev) <= 25_000,
    ensures
        q.h3s.conn.v_peer_mad_spec() >= their_mad(ev),
{
    lemma_unfold_v_peer_mad_spec(q.h3s.conn);
}

proof fn lemma_stays_from(run: Seq<SpecServer>, c: ConnId, m: int, i: int)
    requires
        0 <= m < i < run.len(),
        run[m].slots.contains_key(c),
        stays(run, c, m + 1, i),
    ensures
        stays(run, c, m, i),
        stays(run, c, m, m + 1),
{
    assert forall|k: int| m <= k <= i implies (#[trigger] run[k]).slots.contains_key(c) by {
        if k > m {
            assert(run[k].slots.contains_key(c));
        }
    }
}

/// A slot that was not open stays so, and hears no more of TLS's.
pub(crate) proof fn lemma_shut_log(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        run[k].slots[c].q.log == run[m].slots[c].q.log,
    decreases k - m,
{
    hide(server_ok_run);
    if m < k {
        let i = k - 1;
        assert(stays(run, c, m, i));
        lemma_shut_log(h, cfg, run, units, m, i, c);
        assert(stays(run, c, i, i));
        lemma_who_back(h, cfg, run, units, i, i, c);
        assert(run[k].slots.contains_key(c));
        crate::over::lemma_unit_ended(h, cfg, run, units, i);
        reveal(crate::over::unit_ended);
    }
}

/// What the view `k` says of the life of slot `c`, the whole one being `ls[j]`.
#[verifier::opaque]
pub(crate) open spec fn viewed_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int) -> bool {
    let (f, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
    &&& tls(h, cfg, ls[j], f) == tls_fold(cfg.chains, ls[j].tp, q.log)
    &&& q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp
    &&& ran_ok(q.log, q.tls)
    &&& strip(f) == strip(led_of(run, units, k).0.ls[j].acts) && starts(f) && f.is_prefix_of(ls[j].acts)
    &&& time_of(h, f) == run[k].last_now
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_viewed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        viewed_tls(h, cfg, run, units, ls, k, c, j),
{
    lemma_view_of_tls(h, cfg, run, units, ls, k, c, j, x);
    lemma_view_of_acts(h, cfg, run, units, ls, k, c, j, x);
    reveal(viewed_tls);
}

#[verifier::spinoff_prover]
proof fn lemma_view_of_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        ({
            let (f, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
            &&& tls(h, cfg, ls[j], f) == tls_fold(cfg.chains, ls[j].tp, q.log)
            &&& q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp
            &&& ran_ok(q.log, q.tls)
        }),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let w = led_of(run, units, k).0;
    let (fs, q) = (whole_of(run, units, k), run[k].slots[c].q);
    lemma_stayed_at(h, cfg, run, units, ls, k, n, j, x);
    lemma_read_seen(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    assert(ls[j].tp == w.ls[j].tp);
    lemma_before_unit(h, cfg, ls[j], run[k], w, fs, c, x);
    assert(slot_told(run[k].hist, run[k].cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_of_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        ({
            let f = whole_of(run, units, k)[j];
            &&& strip(f) == strip(led_of(run, units, k).0.ls[j].acts) && starts(f) && f.is_prefix_of(ls[j].acts)
            &&& time_of(h, f) == run[k].last_now
        }),
        starts(led_of(run, units, k).0.ls[j].acts),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let w = led_of(run, units, k).0;
    let fs = whole_of(run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(fs[j]) == strip(w.ls[j].acts) && starts(fs[j])) by {
        reveal(wholes);
    }
    lemma_wholes_upto(h, cfg, run, units, k, n);
    assert(0 <= j < fs.len()) by {
        reveal(wholes);
    }
    assert(fs[j].is_prefix_of(whole_of(run, units, n)[j]));
    assert(time_of(h, w.ls[j].acts) == run[k].last_now && starts(w.ls[j].acts)) by {
        lemma_idled(h, cfg, run, units, k);
        reveal(idled_at);
        assert(w.who.contains_key(c));
        assert(ticks_ok(run[k].hist, w.ls[j])) by {
            reveal(world_ok);
        }
    }
    lemma_blind(h, fs[j]);
    lemma_blind(h, w.ls[j].acts);
}

/// Calls that read no byte of TLS's leave it where it was.
proof fn lemma_deaf_fold(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
        quictls::qsg::unheard::deaf(a, b),
    ensures
        tls_fold(cfg, tp, b) == tls_fold(cfg, tp, a),
    decreases b.len(),
{
    hide(tls::server::spec_on_crypto);
    if a.len() < b.len() {
        let d = b.drop_last();
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        assert(quictls::qsg::unheard::deaf(a, d)) by {
            assert forall|i: int| a.len() <= i < d.len() implies !((#[trigger] d[i]) is Fed) && !(d[i] is Got) by {
                assert(d[i] == b[i]);
            }
        }
        lemma_deaf_fold(cfg, tp, a, d);
        assert(!(b[b.len() - 1] is Fed));
        assert(b.last() == b[b.len() - 1]);
        assert(tls_fold(cfg, tp, b) == tls_fold(cfg, tp, d));
    } else {
        assert(b.take(a.len() as int) =~= b);
    }
}

/// The call of unit `u` in which TLS failed, the connection of slot `c` open before it: one that hears, and that ends the connection.
spec fn ended_call(p: SpecQuicServer, q: SpecQuicServer, now: u64) -> bool {
    &&& quictls::shut::call_at(p, q, now)
    &&& quictls::ends::ended_in(p.h3s.conn, q.h3s.conn, now, false)
    &&& quic::conn::conn_ld_ok(p.h3s.conn) && quic::conn::conn_ld_ok(q.h3s.conn)
    &&& quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls)
}

#[verifier::spinoff_prover]
proof fn lemma_failing_call(cfg: Seq<SpecCertChain>, tp: Seq<u8>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        tls_fold(cfg, tp, old.slots[c].q.log).2 is None,
        tls_fold(cfg, tp, new.slots[c].q.log).2 is Some,
    ensures
        ended_call(old.slots[c].q, new.slots[c].q, old.last_now),
        u is Datagram || u is Pump,
        !(u is Observe),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    if !hears(old, u, new, c) {
        lemma_unit_ended(old, u, new, c);
        assert(p.log.len() <= q.log.len() && q.log.take(p.log.len() as int) == p.log) by {
            reveal(crate::gone_kept::unit_ended);
            reveal(quictls::api_spec::qs_held::log_ext);
        }
        lemma_deaf_fold(cfg, tp, p.log, q.log);
        assert(false);
    }
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(delivered(old, c, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            assert(ended_call(p, q, now)) by {
                lemma_received_call(p, d, path, now, rnd, q, ev);
            }
        },
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            assert(e == c);
            assert(ended_call(p, q, now)) by {
                lemma_pumped_call(p, now, rnd, q, ev, prog);
            }
        },
        _ => {},
    }
}

proof fn lemma_received_call(p: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(p, d, path, now, rnd, q, ev),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        ended_call(p, q, now),
{
    quictls::ends::lemma_over_receive(p, d, path, now, rnd, q, ev);
    assert(quictls::shut::call_at(p, q, now));
    quictls::shut::lemma_shut(p, q, now);
    quictls::ends::lemma_ended_call(p.h3s.conn, q.h3s.conn, now, quictls::resets::tail_of(d), false);
    reveal(receive_step);
}

proof fn lemma_pumped_call(p: SpecQuicServer, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(p, now, rnd, q, ev, prog),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        ended_call(p, q, now),
{
    quictls::ends::lemma_over_pump(p, now, rnd, q, ev, prog);
    assert(quictls::shut::call_at(p, q, now));
    quictls::shut::lemma_shut(p, q, now);
    quictls::ends::lemma_ended_call(p.h3s.conn, q.h3s.conn, now, None, false);
    reveal(pump_step);
}

// =====================================================================================================================
// Its probe timeout
// =====================================================================================================================

/// The probe timeout the connection `b` of slot `n` has is no shorter than the initial round trip gives with the max_ack_delay of `ev`.
proof fn lemma_floor(n: SpecSlot, ev: Seq<SpecTlsEvent>)
    requires
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
        n.q.h3s.conn.ld.now_state().v.rtt[0].smoothed == rtt_init().smoothed,
        n.q.h3s.conn.ld.now_state().v.rtt[0].var == rtt_init().var,
        goes_by(n.q, ev),
        their_mad(ev) <= 25_000,
    ensures
        n.q.h3s.conn.v_pto_spec() >= rtt_base(rtt_init(), their_mad(ev), PacketKind::OneRtt),
{
    lemma_pto_tail(n);
    lemma_mad(n.q, ev);
}

/// Before the call in which TLS failed: it had not, and the round trip was the initial one.
#[verifier::spinoff_prover]
proof fn lemma_before_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        mild_acts(ls[j].acts),
    ensures
        ({
            let p = run[m].slots[c].q;
            let v = p.h3s.conn.ld.now_state().v;
            &&& tls_fold(cfg.chains, ls[j].tp, p.log).2 is None
            &&& v.rtt.contains_key(0) && v.cc.contains_key(0) && run[m].slots[c].addrs.contains_key(0)
            &&& v.rtt[0].smoothed == rtt_init().smoothed && v.rtt[0].var == rtt_init().var
        }),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let p = run[m].slots[c].q;
    let l = ls[j];
    let f0 = whole_of(run, units, m)[j];
    assert(tls_fold(cfg.chains, l.tp, p.log).2 is None) by {
        lemma_viewed(h, cfg, run, units, ls, m, c, j, x);
        crate::home_early::lemma_not_failed(h, cfg, run, units, m, c);
        reveal(viewed_tls);
        reveal(ran_ok);
    }
    assert(mild_acts(f0)) by {
        lemma_viewed(h, cfg, run, units, ls, m, c, j, x);
        reveal(viewed_tls);
        assert forall|v: int| 0 <= v < f0.len() implies mild(#[trigger] f0[v]) by {
            assert(f0[v] == l.acts[v]);
        }
    }
    lemma_mild_rtt(h, cfg, l, f0, x);
    lemma_stayed_at(h, cfg, run, units, ls, m, n, j, x);
    crate::home_pto::lemma_seen_all(h, cfg, ls, run, units, m, c, x);
    let r = p.h3s.conn.ld;
    assert(r.now_state().v.rtt.contains_key(0) && r.now_state().v.cc.contains_key(0) && run[m].slots[c].addrs.contains_key(0) && r.now_state().v.rtt[0]
        == rtt(h, cfg, l, f0, x)) by {
        reveal(crate::home_pto::seen_all);
        reveal(crate::home_ack::stands);
        lemma_slot_zero();
        quic::api_spec::ld_path::lemma_homed(r, 0, r.steps.len() as int);
        assert(r.now_state() == r.at(r.steps.len() as int));
    }
}

/// ... and after it.
#[verifier::spinoff_prover]
proof fn lemma_after_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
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
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe) && !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
        ({
            let v = run[m].slots[c].q.h3s.conn.ld.now_state().v;
            &&& v.rtt.contains_key(0) && v.cc.contains_key(0) && run[m].slots[c].addrs.contains_key(0)
            &&& v.rtt[0].smoothed == rtt_init().smoothed && v.rtt[0].var == rtt_init().var
        }),
        mild_acts(ls[j].acts),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000,
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt_init(), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    // the acts after it say which packets it took
    lemma_cfg_upto(h, cfg, run, units, m + 1);
    lemma_after_call(h, cfg, run, units, ls, m + 1, c, j);
    quictls::qsg::born_rtt::lemma_end_rtt(p, q, run[m].last_now);
    lemma_goes_by(q);
    assert(tls(h, cfg, l, f1).1 == quictls::api_spec::qs_tls::answers(q.log)) by {
        lemma_answers(cfg.chains, l.tp, q);
    }
    let s1 = run[m + 1].slots[c];
    assert(crate::slot_paths::slot_on_paths(s1)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    lemma_zero_kept(run[m], units[m], run[m + 1], c);
    lemma_floor(s1, tls(h, cfg, l, f1).1);
    // its period has its end
    lemma_over(h, cfg, run, units, m, c);
    lemma_over(h, cfg, run, units, m + 1, c);
    assert(!quictls::resets::last_retires(p.h3s.conn, q.h3s.conn));
    lemma_kept_first(run, units, m, c);
}

/// A connection that was there, at view `m`, when TLS failed in unit `m`.
#[verifier::spinoff_prover]
proof fn lemma_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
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
        mild_acts(ls[j].acts),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000,
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt_init(), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
{
    hide(server_ok_run);
    let l = ls[j];
    lemma_before_call(h, cfg, run, units, ls, m, c, j, x);
    assert(tls_fold(cfg.chains, l.tp, run[m + 1].slots[c].q.log).2 is Some) by {
        reveal(viewed_tls);
    }
    lemma_unit_of(h, cfg, run, units, m);
    lemma_failing_call(cfg.chains, l.tp, run[m], units[m], run[m + 1], c);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
    lemma_after_there(h, cfg, run, units, ls, m, c, j, x);
}

proof fn lemma_answers(cs: Seq<SpecCertChain>, tp: Seq<u8>, q: SpecQuicServer)
    requires
        ran_ok(q.log, q.tls),
        q.tls.cfg == cs && q.tls.tp == tp,
    ensures
        tls_fold(cs, tp, q.log).1 == quictls::api_spec::qs_tls::answers(q.log),
{
    reveal(ran_ok);
}

/// The connection at view `k`, by the acts until then: no packet its log says was taken had such a frame.
#[verifier::spinoff_prover]
proof fn lemma_after_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].cfg.chains == cfg.chains,
        mild_acts(ls[j].acts),
        viewed_tls(h, cfg, run, units, ls, k, c, j),
    ensures
        quictls::qsg::born_rtt::quiet_log(run[k].slots[c].q.log),
        run[k].slots[c].q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(run[k].slots[c].q.h3s.conn.rx_log.last()),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let w = led_of(run, units, k).0;
    let f = whole_of(run, units, k)[j];
    assert(mild_acts(f)) by {
        assert forall|v: int| 0 <= v < f.len() implies mild(#[trigger] f[v]) by {
            assert(f[v] == ls[j].acts[v]);
        }
    }
    lemma_mild_strip(f, w.ls[j].acts);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    let q = run[k].slots[c].q;
    assert(told_by(h, run[k].cfg.chains, w.ls[j], q.log) && quictls::api_spec::qs_link::pkts_told(q)) by {
        reveal(crate::client_reset::life_like);
    }
    lemma_mild_told(h, cfg, w.ls[j], q);
}

/// A connection that its first datagram, unit `m`, opened and ended.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_newborn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        mild_acts(ls[j].acts),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000,
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt_init(), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let (old, new) = (run[m], run[m + 1]);
    let q = new.slots[c].q;
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    lemma_unit_of(h, cfg, run, units, m);
    lemma_born_is(old, units[m], new, led_of(run, units, m).0, c);
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, units[m], new, c);
    assert(now == old.last_now);
    assert(new.cfg.chains == cfg.chains) by {
        lemma_cfg_upto(h, cfg, run, units, m + 1);
    }
    lemma_after_call(h, cfg, run, units, ls, m + 1, c, j);
    quictls::qsg::born_rtt::lemma_born_rtt(d, 0, now, r, tp, q, ev);
    assert(quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls)) by {
        reveal(accepted_ok);
    }
    lemma_goes_by(q);
    assert(tls(h, cfg, l, f1).1 == quictls::api_spec::qs_tls::answers(q.log)) by {
        lemma_answers(cfg.chains, l.tp, q);
    }
    let s1 = new.slots[c];
    assert(s1.addrs.contains_key(0));
    assert(crate::slot_paths::slot_on_paths(s1)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    lemma_slot_zero();
    lemma_floor(s1, tls(h, cfg, l, f1).1);
    lemma_born_end(h, cfg, run, units, m, c, d, now, r, tp, ev);
}

#[verifier::spinoff_prover]
proof fn lemma_born_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, d: Seq<u8>, now: u64, r: SpecRand,
    tp: quic::tp::TransportParams, ev: Seq<AppEvent>)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        accepted_ok(d, 0, now, r, tp, Some(run[m + 1].slots[c].q), ev),
        now == run[m].last_now,
        run[m + 1].last_now == run[m].last_now,
        run[m + 1].slots[c].q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(run[m + 1].slots[c].q.h3s.conn.rx_log.last()),
    ensures
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
{
    let q = run[m + 1].slots[c].q;
    let c0 = quictls::ends::lemma_over_accept(d, 0, now, r, tp, q, ev);
    quictls::ends::lemma_ended_call(c0, q.h3s.conn, now, None, false);
    lemma_over(h, cfg, run, units, m + 1, c);
    reveal(state_told);
    reveal(quictls::ends::ended_in);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// No timer but that of unit `m` could have ended it, and unit `m` is none.
#[verifier::spinoff_prover]
proof fn lemma_no_timed_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        !(units[m] is Timer),
    ensures
        !timed_slot(run, units, k, i, c),
{
    hide(server_ok_run);
    if timed_slot(run, units, k, i, c) {
        if k < m {
            assert(stays(run, c, k, i));
            assert(run[m].slots.contains_key(c));
            assert(stays(run, c, k + 1, m)) by {
                assert forall|t: int| k + 1 <= t <= m implies (#[trigger] run[t]).slots.contains_key(c) by {}
            }
            lemma_shut_log(h, cfg, run, units, k + 1, m, c);
            assert(false);
        } else if k > m {
            assert(stays(run, c, m + 1, k));
            lemma_shut_log(h, cfg, run, units, m + 1, k, c);
            assert(false);
        }
        assert(false);
    }
}

/// Unit `m`, that ended the connection, TLS having failed by then: the period from then on is over at view `i`.
#[verifier::spinoff_prover]
proof fn lemma_waited_out(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        !(units[m] is Timer),
        exists|k: int| #[trigger] timed_slot(run, units, k, i, c),
    ensures
        false,
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
    lemma_who_back(h, cfg, run, units, i, i, c);
    crate::gone_lift::lemma_why_of(h, cfg, run, units, ts, m, i, c, a, since_to(run, units, i, c, Some(end_of(run, m, c)), None));
    assert forall|k: int| !#[trigger] timed_slot(run, units, k, i, c) by {
        lemma_no_timed_slot(h, cfg, run, units, m, i, k, c);
    }
}

/// The period that unit `m` set, as view `i` has it.
#[verifier::spinoff_prover]
proof fn lemma_kept_till(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
{
    hide(run_ok);
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
}

/// Of the whole life of a connection to `x` that a failed handshake ended: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_by_tls(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    let (a, a0) = (l.acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
    let at = l.acts.last()->Gone_at;
    assert(at == run[i].hist.len() as int);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let e = choose|e: int| #[trigger] tls_failed_at(h, cfg, l, a, e);
    assert(stays(run, c, m + 1, i));
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    assert(stays(run, c, i, i));
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_tls_there(h, cfg, run, units, ls, m, i, c, j, x, a, a0, e);
    let f = whole_of(run, units, m + 1)[j];
    lemma_mild_gone(l.acts);
    lemma_ended_server(h, cfg, run, units, ls, m, i, c, j, x, e);
    lemma_ended_acts(h, cfg, run, units, ts, ls, m, i, c, j, x, e);
}

/// The server's side of that end: its probe timeout, and its period.
#[verifier::spinoff_prover]
proof fn lemma_ended_server(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        mild_acts(ls[j].acts),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000,
    ensures
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt_init(), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
{
    hide(server_ok_run);
    if run[m].slots.contains_key(c) {
        lemma_stays_from(run, c, m, i);
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_who_back(h, cfg, run, units, m, m + 1, c);
        lemma_there(h, cfg, run, units, ls, m, c, j, x);
    } else {
        lemma_newborn(h, cfg, run, units, ls, m, c, j);
    }
}

/// ... and what the acts say of the time it took.
#[verifier::spinoff_prover]
proof fn lemma_ended_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        one_address(h, ls[j], x),
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        mild_acts(ls[j].acts.drop_last()),
        !token_came(h, ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        !was_reset(ls[j].acts.drop_last()),
        !asked_ever(h, ls[j].acts.drop_last()),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, ls[j].acts.drop_last()), k) < spent_count(k),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt_init(), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let l = ls[j];
    let f = whole_of(run, units, m + 1)[j];
    let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec() as int;
    lemma_ended_time(h, cfg, run, units, ts, ls, m, i, c, j, x);
    assert(f.len() <= l.acts.len() && f =~= l.acts.take(f.len() as int));
    lemma_ended_home(h, cfg, l, e, f, x, run[m].last_now as int, pto);
}

/// The server's period is over by the time the acts had taken when the slot was gone.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        one_clock(h),
        !token_came(h, ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        !was_reset(ls[j].acts.drop_last()),
        !asked_ever(h, ls[j].acts.drop_last()),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, ls[j].acts.drop_last()), k) < spent_count(k),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
    ensures
        run[m].last_now + 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() <= time_of(h, ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    let (a, a0) = (l.acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
    let at = l.acts.last()->Gone_at;
    assert(at == run[i].hist.len() as int);
    crate::gone_lift::lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, l.acts);
    crate::gone_lift::lemma_why_blind(h, a0, a, at);
    // The period that unit set is over at view `i`: its closed connection has no other reason.
    lemma_kept_till(h, cfg, run, units, m, i, c);
    crate::gone_lift::lemma_why_told(h, cfg, run, units, ts, m, i, c, a0);
    assert forall|k: int| !#[trigger] timed_slot(run, units, k, i, c) by {
        lemma_no_timed_slot(h, cfg, run, units, m, i, k, c);
    }
    assert(end_of(run, m, c) <= run[i].last_now);
}

/// The acts of that life: TLS failed at `e`, no later than `f`, whose time is `t0`.
#[verifier::spinoff_prover]
proof fn lemma_ended_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: int, f: Seq<Act>, x: Addr, t0: int, pto: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 0,
        f.len() <= l.acts.len() && f == l.acts.take(f.len() as int),
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        mild_acts(l.acts.drop_last()),
        tls(h, cfg, l, f).2 is Some,
        time_of(h, f) <= t0,
        pto >= rtt_base(rtt_init(), their_mad(tls(h, cfg, l, f).1), PacketKind::OneRtt),
        t0 + 3 * pto <= time_of(h, l.acts.drop_last()),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    assert(e <= f.len()) by {
        if f.len() < e {
            assert(f =~= a.take(f.len() as int));
            lemma_failed_ends(h, cfg, l, f);
        }
    }
    assert(a.take(e) =~= l.acts.take(e) && f =~= l.acts.take(f.len() as int));
    crate::gone_idle::lemma_time_on(h, l, e, f.len() as int);
    assert(homebody(h, a, x) && (a[0] is Opened || a[0] is Refused)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < a.len() implies home_act(h, #[trigger] a[v], x) by {
            assert(a[v] == l.acts[v]);
        }
        assert(a[0] == l.acts[0]);
    }
    assert(tls(h, cfg, l, f) == tls(h, cfg, l, a.take(e))) by {
        assert(f.take(e) =~= a.take(e));
        lemma_stopped(h, cfg, l, f, e);
    }
    lemma_tls_over(h, cfg, l, a, e, x, t0, pto);
}

/// TLS had failed by the view after unit `m`: the acts until then hold the first `e`.
#[verifier::spinoff_prover]
proof fn lemma_tls_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr,
    a: Seq<Act>, a0: Seq<Act>, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        a == ls[j].acts.drop_last(),
        a0 == led_of(run, units, i).0.ls[j].acts,
        strip(a) == strip(a0),
        starts(a) && starts(a0),
        tls_failed_at(h, cfg, ls[j], a, e),
    ensures
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000,
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let l = ls[j];
    assert(run[m + 1].slots.contains_key(c));
    lemma_viewed(h, cfg, run, units, ls, i, c, j, x);
    lemma_viewed(h, cfg, run, units, ls, m + 1, c, j, x);
    lemma_shut_log(h, cfg, run, units, m + 1, i, c);
    let (fi, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, l, l, fi);
    assert(tls(h, cfg, l, a) == tls(h, cfg, l, fi));
    lemma_stopped(h, cfg, l, a, e);
    assert(tls(h, cfg, l, f) == tls(h, cfg, l, fi));
}

} // verus!
