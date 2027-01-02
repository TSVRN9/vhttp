//! `master::gone_took` of the server's own lives (`lemma_lift_took`): the unit that ended the connection took one packet, the last of the
//! life's (quictls `lemma_one_heard`), the PTO it left is what the packet's first frames gave (gone_took.rs), and gone_lift.rs carries the end
//! of the period to the drop (RFC 9000 §10.2).
#![allow(unused_imports)]
use crate::gone_pn::numbers_out;
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::critic::ended::lemma_upto_bounds;
use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_kept::heard_at;
use crate::gone_lift::*;
use crate::gone_tied::held_in;
use crate::gone_told::*;
use crate::gone_took::{left_by, lemma_left, lemma_left_kept};
use crate::fated::tp_is;
use crate::h3_told::is_said;
#[cfg(verus_keep_ghost)]
use crate::ending_heard::cuts_here;
#[cfg(verus_keep_ghost)]
use crate::judged_run::ends_here;
use crate::heard::*;
use crate::heard_step::{act_of, rx_stepped};
use crate::home::*;
use crate::home_ack::one_addr;
use crate::home_fired::viewed;
use crate::home_log::{lemma_answers_got, lemma_tp_same};
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::ld_path::homed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::api_spec::ld_run::clamped;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::pkt_retires;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, got_pkts, may_follow, may_take};
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_ran::ack_tp_in;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, tls_fold};
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::ends::*;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_late::{app_only, fed_then_app};
use quictls::qsg::heard_one::*;
use quictls::resets::{last_retires, tail_of};
use quictls::shut::{call_at, lemma_shut};
use crate::gone_fed::{fed_kept, just_fed, lemma_before_fed, lemma_just_fed};

verus! {

// =====================================================================================================================
// The packet among the acts
// =====================================================================================================================

/// `took_last` with and without loss recovery's acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_blind(a: Seq<Act>, g: Seq<Act>, s: int) -> (v: int)
    requires
        strip(a) == strip(g),
        starts(g),
        took_far(g, s),
    ensures
        took_far(a, v),
        strip(a.take(v)) == strip(g.take(s)),
        blank(a[v]) == blank(g[s]),
{
    let v = lemma_place(a, g, s);
    assert(v > 0) by {
        lemma_strip_len(g.take(s));
        assert(g.take(s)[0] == g[0]);
        assert(v == 0 ==> strip(a.take(v)).len() == 0);
    }
    assert(live_act(a[v]) && a[v] is Opened);
    assert forall|t: int| v < t < a.len() implies !live_act(#[trigger] a[t]) && !heard_act(a[t]) by {
        if live_act(a[t]) || heard_act(a[t]) {
            let n = lemma_place(g, a, t);
            lemma_place_order(g, a, v, t, s, n);
            assert(live_act(g[n]) || heard_act(g[n]));
        }
    }
    assert forall|t: int| 0 <= t < v && dgram_of(#[trigger] a[t]) is Some implies dgram_of(a[t]) != dgram_of(a[v]) by {
        let n = lemma_place(g, a, t);
        lemma_place_order(g, a, t, v, n, s);
        assert(dgram_of(g[n]) == dgram_of(a[t]));
    }
    assert(blank(a[v]) == blank(g[s]));
    assert(!fed_kept(a, v));
    v
}

/// `took_last`, but that bytes for TLS excuse nothing, save those right before a 1-RTT packet (`fed_kept`).
pub open spec fn took_far(a: Seq<Act>, s: int) -> bool {
    &&& 0 < s < a.len() && a[s] is Opened && !works_on(a, s + 1)
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
    &&& forall|i: int| 0 <= i < s && dgram_of(#[trigger] a[i]) is Some ==> dgram_of(a[i]) != dgram_of(a[s])
    &&& !fed_kept(a, s)
}

/// The entry of the act `t` of a log's, if it is TLS's.
proof fn lemma_log_fed(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, t: int) -> (e: int)
    requires
        0 <= n && k <= log.len(),
        0 <= t < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[t] is Tls,
    ensures
        n <= e < k,
        log[e] is Fed,
        log_acts(log, n, e, at, r, m).len() == t,
    decreases k,
{
    let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
    if t < xs.len() {
        assert(ys[t] == xs[t]);
        lemma_log_fed(log, n, k - 1, at, r, m, t)
    } else {
        k - 1
    }
}

/// Of the unit's acts, a packet after bytes for TLS is a 1-RTT packet: `receive` calls TLS once the datagram's packets are through, and a
/// pump takes 1-RTT packets alone.
pub(crate) open spec fn fed_first_app(ys: Seq<Act>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ys.len() && (#[trigger] ys[i]) is Tls && (#[trigger] ys[j]) is Opened ==> ys[j]->Opened_p.kind is OneRtt
}

#[verifier::spinoff_prover]
proof fn lemma_log_order(a: Seq<TlsCall>, b: Seq<TlsCall>, at: int, r: int, m: nat)
    requires
        a.len() <= b.len(),
        forall|i: int, k: int| a.len() <= i < k < b.len() && (#[trigger] b[i]) is Fed && (#[trigger] b[k]) is Got ==> app_only(b[k]),
    ensures
        fed_first_app(log_acts(b, a.len() as int, b.len() as int, at, r, m)),
{
    let (e, len) = (a.len() as int, b.len() as int);
    let ys = log_acts(b, e, len, at, r, m);
    assert forall|i: int, j: int| 0 <= i < j < ys.len() && (#[trigger] ys[i]) is Tls && (#[trigger] ys[j]) is Opened implies ys[j]->Opened_p.kind is OneRtt by {
        let x = lemma_log_fed(b, e, len, at, r, m, i);
        let y = crate::gone_lead::lemma_log_at(b, e, len, at, r, m, j);
        if y <= x {
            crate::gone_lead::lemma_log_longer(b, e, y, x, at, r, m);
        }
        assert(app_only(b[y]));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_led_order(old: SpecServer, unit: Unit, new: SpecServer, c: ConnId, at: int, rd: int, m: nat)
    requires
        hears(old, unit, new, c),
        unit_ok(old, unit, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        fed_first_app(log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, at, rd, m)),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let (a, b) = (s.q.log, n.q.log);
    match unit {
        Unit::Datagram { d, from, now, rnd } => {
            assert(delivered(old, c, d, from, now, rnd, new)) by {
                reveal(hears);
            }
            assert(a.len() <= b.len()) by {
                crate::gone_lead::lemma_led_grew(s, d, from, now, rnd, n);
            }
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
            assert(fed_then_app(a, b)) by {
                reveal(receive_step);
            }
            reveal(fed_then_app);
        },
        Unit::Pump { now, rnd } => {
            assert(pumped(old, unit, new).0 == c) by {
                reveal(hears);
            }
            lemma_pumped_is(old, unit, new);
            let (cid, ev, prog) = pumped(old, unit, new);
            crate::heard_step::lemma_pump_rx(s.q, now, rnd, n.q, ev, prog);
            assert(a.len() <= b.len()) by {
                reveal(crate::heard_step::rx_stepped);
                reveal(quictls::api_spec::qs_heard::log_by);
                reveal(log_ext);
            }
            reveal(quictls::api_spec::qs_late::late);
        },
        _ => {
            reveal(hears);
        },
    }
    lemma_log_order(a, b, at, rd, m);
}

/// The acts of a log are of the datagram, or TLS's.
pub(crate) proof fn lemma_log_dgram(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> (#[trigger] log_acts(log, n, k, at, r, m)[v]) is Tls || dgram_of(
            log_acts(log, n, k, at, r, m)[v],
        ) == Some(at),
    decreases k,
{
    if n < k && 0 < k {
        lemma_log_dgram(log, n, k - 1, at, r, m);
    }
}

/// The one entry of a log that took a packet, of whose acts the first alone took something.
proof fn lemma_log_only(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat) -> (e: int)
    requires
        0 <= n && k <= log.len(),
        ({
            let ys = log_acts(log, n, k, at, r, m);
            &&& ys.len() > 0 && ys[0] is Opened
            &&& forall|t: int| 1 <= t < ys.len() ==> !heard_act(#[trigger] ys[t])
        }),
    ensures
        n <= e < k,
        log[e] is Got,
        log_acts(log, n, k, at, r, m)[0] == act_of(log[e], at, r, seen_acts(log, n, log[e], m)),
        forall|i: int| n <= i < k && i != e ==> !((#[trigger] log[i]) is Got) && !(log[i] is Fed),
    decreases k,
{
    let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
    if xs.len() == 0 {
        lemma_log_deaf(log, n, k - 1, at, r, m);
        k - 1
    } else {
        assert forall|t: int| 1 <= t < xs.len() implies !heard_act(#[trigger] xs[t]) by {
            assert(ys[t] == xs[t]);
        }
        assert(ys[0] == xs[0]);
        if kept(log[k - 1]) {
            assert(!heard_act(ys[xs.len() as int]));
        }
        lemma_log_only(log, n, k - 1, at, r, m)
    }
}

/// The acts `b` go on from the first `n` with those of one log and what HTTP/3 made of them; the last packet taken is of these, the first of its
/// datagram: it is the first of them all.
proof fn lemma_first_act(b: Seq<Act>, n: int, ys: Seq<Act>, ss: Seq<Act>, at: int, v: int)
    requires
        took_far(b, v),
        0 <= n <= v,
        b.skip(n) == ys + ss,
        forall|t: int| 0 <= t < ss.len() ==> is_said(#[trigger] ss[t]),
        forall|t: int| 0 <= t < ys.len() ==> (#[trigger] ys[t]) is Tls || dgram_of(ys[t]) == Some(at),
        fed_first_app(ys),
    ensures
        v == n,
        ys.len() > 0,
        ys[0] == b[v],
        forall|t: int| 1 <= t < ys.len() ==> !heard_act(#[trigger] ys[t]),
{
    assert(b.skip(n).len() == b.len() - n && (ys + ss).len() == ys.len() + ss.len());
    assert forall|t: int| n <= t < b.len() implies #[trigger] b[t] == (ys + ss)[t - n] by {
        assert(b.skip(n)[t - n] == b[t]);
    }
    let i = v - n;
    assert(i < ys.len()) by {
        if i >= ys.len() {
            assert(is_said(ss[i - ys.len()]));
        }
    }
    assert(dgram_of(b[v]) == Some(at));
    if i > 0 {
        assert(b[v - 1] == ys[i - 1] && b[v] == ys[i]);
        if ys[i - 1] is Tls {
            lemma_before_fed(b, v);
            assert(ys[i] is Opened);
        }
        assert(false);
    }
    assert forall|t: int| 1 <= t < ys.len() implies !heard_act(#[trigger] ys[t]) by {
        assert(b[n + t] == ys[t]);
    }
}

/// Of the first acts, if the packet is one of them.
pub(crate) proof fn lemma_took_first_acts(b: Seq<Act>, a: Seq<Act>, v: int)
    requires
        b.is_prefix_of(a),
        v < b.len(),
        took_far(a, v),
    ensures
        took_far(b, v),
{
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == a[i] by {}
    assert(b[v] == a[v]);
    if works_on(b, v + 1) {
        let i = choose|i: int| v + 1 <= i < b.len() && #[trigger] live_act(b[i]);
        assert(live_act(a[i]));
        assert(works_on(a, v + 1));
    }
    assert forall|i: int| v < i < b.len() implies !heard_act(#[trigger] b[i]) by {
        assert(b[i] == a[i]);
    }
    assert forall|i: int| 0 <= i < v && dgram_of(#[trigger] b[i]) is Some implies dgram_of(b[i]) != dgram_of(b[v]) by {
        assert(b[i] == a[i]);
    }
    assert(b.take(v) =~= a.take(v));
    assert(!fed_kept(b, v));
}

// =====================================================================================================================
// The call that took it
// =====================================================================================================================

/// The client's transport parameters, for the packet of entry `k`, are what the acts `q` before the call say.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_tp(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: SpecQuicServer, n: SpecQuicServer, k: int, d: Option<Seq<u8>>, rt: Seq<u8>)
    requires
        rx_stepped(o, n, d, rt),
        o.tls.cfg == cfg.chains && o.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, o.log),
        o.log.len() <= k < n.log.len() && n.log[k] is Got,
        forall|i: int| o.log.len() <= i < k ==> !((#[trigger] n.log[i]) is Fed),
    ensures
        n.log[k]->Got_seen <= k,
        tp_is(h, cfg, l, q, ack_tp_in(n.log.take(n.log[k]->Got_seen as int))),
{
    hide(tls::server::spec_on_crypto);
    let (b, c, s) = (n.log, n.log.take(k), n.log[k]->Got_seen as int);
    assert(acts_ok(cfg.chains, l.tp, b) && quictls::api_spec::qs_tls::ran_ok(b, n.tls) && log_ext(o.log, b)) by {
        reveal(rx_stepped);
        reveal(quictls::api_spec::qs_heard::log_by);
    }
    assert(may_follow(cfg.chains, l.tp, c, b[k])) by {
        reveal(acts_ok);
    }
    let d = b[k]->Got_d;
    assert(s <= k && forall|i: int| s <= i < k ==> got_from(#[trigger] c[i], d)) by {
        reveal(got_ok);
        reveal(may_take);
    }
    lemma_answers_got(c, s, d);
    lemma_fold_unfed(cfg.chains, l.tp, o.log, b, k);
    lemma_answered_at(b, n.tls, k);
    assert(b.take(k).take(s) =~= b.take(s));
    lemma_tp_same(b.take(s));
}

/// Closing with an application's error (RFC 9000 §10.2.3): only HTTP/3 and the application close so.
pub open spec fn app_closing(c: SpecConn) -> bool {
    c.v_phase_spec() is Closing && (c.v_close_spec() matches Some((app, _, _)) && app)
}

/// We closed with an application's error.
pub open spec fn closed_app(h: Seq<Ev>, a: Seq<Act>) -> bool {
    closed_by_us(h, a) matches Some((app, _)) && app
}

/// Closing with a close that only the call that took the packet makes, once all of it was taken: HTTP/3's or the application's, or the
/// glue's for the AEAD's limits.
pub open spec fn whole_closing(c: SpecConn) -> bool {
    app_closing(c) || crate::gone_aead::aead_closing(c)
}

/// We closed so.
pub open spec fn closed_whole(h: Seq<Ev>, a: Seq<Act>) -> bool {
    closed_app(h, a) || crate::gone_aead::closed_aead(h, a)
}

/// The connection was kept from the packet that ends the acts `n` of `a` on for three times the PTO that all of it left.
pub open spec fn lasted_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a)
}

/// With path 0 alone, three of the PTO that the packet left are no more than the longest it may be kept for.
pub open spec fn long_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot) -> bool {
    (forall|p: PathId| #[trigger] n.addrs.contains_key(p) <==> p == 0) ==> 3 * n.q.h3s.conn.v_pto_spec() <= ended_for(h, cfg, l, q.push(y), true)
}

/// ... said of every address that the acts before the packet and the packet were at: a server on one path cannot tell the period of a client that
/// moved from the acts' longest.
pub open spec fn long_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot) -> bool {
    forall|x: Addr| #[trigger] homebody(h, q, x) && home_act(h, y, x) && q.len() > 0 && (q[0] is Opened || q[0] is Refused) ==> long_pto(h, cfg, l,
        q, y, n)
}

/// With path 0 alone, three of the PTO that the packet left, where all its frames were taken, are no more than what they give.
pub open spec fn whole_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot) -> bool {
    (forall|p: PathId| #[trigger] n.addrs.contains_key(p) <==> p == 0) ==> 3 * n.q.h3s.conn.v_pto_spec() <= kept_for(h, cfg, l, q.push(y), false)
}

/// What such a call left: `y` is the packet, after the whole acts `q`.
#[verifier::opaque]
pub open spec fn first_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, now: u64) -> bool {
    let p = n.q.h3s.conn.v_pto_spec();
    &&& p == u64::MAX || 3 * p >= ended_for(h, cfg, l, q.push(y), false)
    // HTTP/3 closed for what the packet brought, or the AEAD's limits were met: all its frames had been taken
    &&& whole_closing(n.q.h3s.conn) ==> p == u64::MAX || 3 * p >= kept_for(h, cfg, l, q.push(y), false)
    &&& long_at(h, cfg, l, q, y, n)
    &&& app_closing(n.q.h3s.conn) ==> whole_pto(h, cfg, l, q, y, n)
    &&& ended_in(s.q.h3s.conn, n.q.h3s.conn, now, false)
}

/// Three times the PTO after the packet's first `f` frames.
#[verifier::spinoff_prover]
proof fn lemma_first_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, now: u64, x: Addr, k: int, f: int)
    requires
        y is Opened && n.q.log[k] is Got && y->Opened_p == n.q.log[k]->Got_p,
        home_act(h, y, x),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        s.q.h3s.conn.v_phase_spec() is Open,
        took_first(s.q.h3s.conn, n.q.h3s.conn, n.q.log, k, f, now),
        tp_is(h, cfg, l, q, ack_tp_in(n.q.log.take(n.q.log[k]->Got_seen as int))),
        homed(n.q.h3s.conn.ld, 0),
        n.q.h3s.conn.hs.peer_tp == s.q.h3s.conn.hs.peer_tp,
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        quictls::api_spec::qs_gone::timer_told(s.q),
        quic::api_spec::ld_gone::some_early(s.q.h3s.conn.ld.now_state(), n.q.h3s.conn.ld.now_state()) ==> y->Opened_p.kind is Handshake
            && !quic::api_spec::ld_gone::given_up(s.q.h3s.conn.ld.now_state(), PacketKind::Initial),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        ({
            let p = n.q.h3s.conn.v_pto_spec();
            &&& p == u64::MAX || 3 * p >= ended_for(h, cfg, l, q.push(y), false)
            &&& f == y->Opened_p.frames.len() ==> p == u64::MAX || 3 * p >= kept_for(h, cfg, l, q.push(y), false)
        }),
        f == y->Opened_p.frames.len() ==> whole_pto(h, cfg, l, q, y, n),
        long_pto(h, cfg, l, q, y, n),
{
    let (a, b) = (s.q.h3s.conn, n.q.h3s.conn);
    let (e, z) = (a.ld, b.ld);
    let tp = ack_tp_in(n.q.log.take(n.q.log[k]->Got_seen as int));
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(crate::home_pto::seen_all(h, cfg, l, q, e, s.addrs, x) && sync(h, cfg, l, q, e.now_state(), 0, x) && q.len() > 0 && (q[0] is Opened
        || q[0] is Refused) && ack_tp_in(s.q.log).mad == their_mad(tls(h, cfg, l, q).1) && pto_count(h, cfg, l, q) == e.now_state().v.pto_count) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    reveal(took_first);
    assert(quic::api_spec::ld_run::ld_ok(z)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    lemma_left(h, cfg, l, q, y, f, e, z, s.addrs, x, now, tp);
    if quic::api_spec::ld_gone::some_early(e.now_state(), z.now_state()) {
        assert(discarded(h, cfg, l, q, PacketKind::Initial) == quic::api_spec::ld_gone::given_up(e.now_state(), PacketKind::Initial)) by {
            reveal(crate::home_pto::seen_all);
        }
    }
    lemma_left_kept(h, cfg, l, q, y, f, e, z, x);
    lemma_pto_tail(n);
    assert(b.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1)) by {
        lemma_unfold_v_peer_mad_spec(a);
        lemma_unfold_v_peer_mad_spec(b);
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
    assert(q.push(y).last() == y);
    assert(homebody(h, q, x)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    crate::gone_took::lemma_left_long(h, cfg, l, q, y, f, x);
    crate::gone_took::lemma_upto_cut(h, cfg, l, q.push(y), f, y->Opened_p.frames.len());
    if forall|p: PathId| #[trigger] n.addrs.contains_key(p) <==> p == 0 {
        crate::pto_one::lemma_pto_one(n);
    }
    lemma_upto_bounds(h, cfg, l, q.push(y), f, y->Opened_p.frames.len());
    if f == y->Opened_p.frames.len() {
        assert(homebody(h, q, x)) by {
            reveal(counts_seen);
            reveal(home_slot);
        }
        lemma_cut_whole(h, cfg, l, q, y, x);
    }
}

/// Cut after all its frames, the packet is the packet.
proof fn lemma_cut_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, x: Addr)
    requires
        y is Opened,
        home_act(h, y, x),
        homebody(h, q, x),
        q.len() > 0,
        q[0] is Opened || q[0] is Refused,
    ensures
        kept_cut(h, cfg, l, q.push(y), y->Opened_p.frames.len() as int, false) == kept_for(h, cfg, l, q.push(y), false),
{
    let (a, n) = (q.push(y), y->Opened_p.frames.len() as int);
    assert(y->Opened_p.frames.take(n) =~= y->Opened_p.frames);
    assert(cut_to(y, n) == y);
    assert(a.drop_last() =~= q && a.last() == y);
    crate::home::lemma_home_push(h, q, y, x);
    lemma_home_path(h, cfg, l, q, x);
    lemma_home_path(h, cfg, l, a, x);
    reveal(kept_cut);
}

/// If it had us retire the last connection ID, the packet says so.
pub(crate) proof fn lemma_first_retires(o: SpecQuicServer, n: SpecQuicServer, k: int, y: Act)
    requires
        log_ext(o.log, n.log),
        one_got(o.log, n.log, k),
        pkts_told(n),
        last_retires(o.h3s.conn, n.h3s.conn),
        y is Opened && y->Opened_p == n.log[k]->Got_p,
    ensures
        asks_retire(y),
{
    lemma_one_pkt(o.log, n.log, k);
    reveal(pkts_told);
    let c = n.h3s.conn;
    assert(rx_pkts(c).last() == c.rx_log.last().p);
    let i = choose|i: int| 0 <= i < c.rx_log.last().p.frames.len() && quic::conn::retires(#[trigger] c.rx_log.last().p.frames[i]);
    assert(y->Opened_p.frames[i] == c.rx_log.last().p.frames[i]);
}

/// The period, by the call.
pub(crate) proof fn lemma_first_ends(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, rnd: SpecRand, ev: Seq<AppEvent>, now: u64)
    requires
        receive_step(o, d, path, now, rnd, n, ev),
        o.h3s.conn.v_phase_spec() is Open,
    ensures
        ended_in(o.h3s.conn, n.h3s.conn, now, false),
{
    lemma_over_receive(o, d, path, now, rnd, n, ev);
    assert(call_at(o, n, now));
    lemma_shut(o, n, now);
    lemma_ended_call(o.h3s.conn, n.h3s.conn, now, tail_of(d), false);
}

/// Loss recovery goes on on path 0.
pub(crate) proof fn lemma_first_homed(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>, now: u64)
    requires
        receive_step(o, d, 0, now, rnd, n, ev),
        o.h3s.conn.v_phase_spec() is Open,
        o.h3s.conn.rs is Some,
        quictls::qsg::went::lone(o, 0),
    ensures
        homed(n.h3s.conn.ld, 0),
{
    quictls::qsg::went::lemma_went_receive(o, d, 0, now, rnd, n, ev);
    lemma_slot_zero();
}

/// The slot of a connection with one address has path 0 alone.
pub(crate) proof fn lemma_slot_lone(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.rs is Some,
    ensures
        quictls::qsg::went::lone(s.q, 0),
{
    reveal(counts_seen);
    reveal(home_slot);
}

/// What the call logged, and the client's transport parameters by then.
pub(crate) proof fn lemma_slot_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>, now: u64,
    k: int)
    requires
        receive_step(o, d, 0, now, rnd, n, ev),
        o.tls.cfg == cfg.chains && o.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, o.log),
        o.log.len() <= k < n.log.len() && n.log[k] is Got,
        forall|i: int| o.log.len() <= i < k ==> !((#[trigger] n.log[i]) is Fed),
    ensures
        log_ext(o.log, n.log),
        n.log[k]->Got_seen <= k,
        tp_is(h, cfg, l, q, ack_tp_in(n.log.take(n.log[k]->Got_seen as int))),
{
    crate::heard_step::lemma_receive_rx(o, d, 0, now, rnd, n, ev);
    assert(log_ext(o.log, n.log)) by {
        reveal(quictls::api_spec::qs_heard::log_by);
    }
    lemma_first_tp(h, cfg, l, q, o, n, k, Some(d), rnd.tls);
}

/// Its PTO.
#[verifier::spinoff_prover]
proof fn lemma_slot_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>, now: u64,
    x: Addr, k: int)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        quictls::api_spec::tls_broke::unbroken(s.q),
        quictls::api_spec::qs_acts::acts_ok(n.q.tls.cfg, n.q.tls.tp, n.q.log),
        !(n.q.h3s.conn.v_phase_spec() is Open),
        one_got(s.q.log, n.q.log, k),
        y is Opened && y->Opened_p == n.q.log[k]->Got_p,
        home_act(h, y, x),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        s.q.h3s.conn.rs is Some,
        n.q.log[k]->Got_seen <= k,
        tp_is(h, cfg, l, q, ack_tp_in(n.q.log.take(n.q.log[k]->Got_seen as int))),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        ({
            let p = n.q.h3s.conn.v_pto_spec();
            &&& p == u64::MAX || 3 * p >= ended_for(h, cfg, l, q.push(y), false)
            &&& whole_closing(n.q.h3s.conn) ==> p == u64::MAX || 3 * p >= kept_for(h, cfg, l, q.push(y), false)
        }),
        app_closing(n.q.h3s.conn) ==> whole_pto(h, cfg, l, q, y, n),
        long_pto(h, cfg, l, q, y, n),
{
    hide(tp_is);
    let f = lemma_one_heard(s.q, d, 0, now, rnd, n.q, ev, k);
    lemma_slot_lone(h, cfg, l, q, s, now, x);
    lemma_first_homed(s.q, n.q, d, rnd, ev, now);
    lemma_first_pto(h, cfg, l, q, y, s, n, now, x, k, f);
    if whole_closing(n.q.h3s.conn) {
        if app_closing(n.q.h3s.conn) {
            lemma_one_app(s.q, d, 0, now, rnd, n.q, ev, k);
        } else {
            quictls::qsg::aead_end::lemma_one_aead(s.q, d, 0, now, rnd, n.q, ev, k);
        }
        lemma_first_pto(h, cfg, l, q, y, s, n, now, x, k, y->Opened_p.frames.len() as int);
    }
}

/// The call.
#[verifier::spinoff_prover]
proof fn lemma_slot_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>, now: u64,
    x: Addr, k: int)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        quictls::api_spec::tls_broke::unbroken(s.q),
        !(n.q.h3s.conn.v_phase_spec() is Open),
        one_got(s.q.log, n.q.log, k),
        y is Opened && y->Opened_p == n.q.log[k]->Got_p,
        home_act(h, y, x),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        s.q.h3s.conn.rs is Some,
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        pkts_told(n.q),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        first_ended(h, cfg, l, q, y, s, n, now),
{
    assert(forall|i: int| s.q.log.len() <= i < k ==> !((#[trigger] n.q.log[i]) is Fed)) by {
        reveal(quictls::api_spec::tls_broke::unfed);
    }
    lemma_slot_log(h, cfg, l, q, s.q, n.q, d, rnd, ev, now, k);
    assert(quictls::api_spec::qs_acts::acts_ok(n.q.tls.cfg, n.q.tls.tp, n.q.log)) by {
        crate::heard_step::lemma_receive_rx(s.q, d, 0, now, rnd, n.q, ev);
    }
    lemma_slot_pto(h, cfg, l, q, y, s, n, d, rnd, ev, now, x, k);
    lemma_first_ends(s.q, n.q, d, 0, rnd, ev, now);
    reveal(first_ended);
}

// =====================================================================================================================
// The unit
// =====================================================================================================================

/// The entry of the packet in the log of a slot that heard: the first of the unit's acts is of it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_entry(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, v: int) -> (k: int)
    requires
        went_on(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Observe),
        took_far(w2.ls[j].acts, v),
        w.ls[j].acts.len() <= v,
    ensures
        v == w.ls[j].acts.len(),
        hears(old, u, new, c),
        one_got(old.slots[c].q.log, new.slots[c].q.log, k),
        w2.ls[j].acts[v] matches Act::Opened { p, .. } && p == new.slots[c].q.log[k]->Got_p,
        w.ls[j].acts.is_prefix_of(w2.ls[j].acts),
        forall|t: int| v <= t < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[t]) is Sent),
{
    let (ys, ss) = lemma_unit_parts(h, old, u, new, w, w2, c, j);
    let (n, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
    let (e, log) = (old.slots[c].q.log.len() as int, new.slots[c].q.log);
    if !hears(old, u, new, c) {
        assert(b.skip(n)[v - n] == b[v]);
        assert(sent_or_said(ss[v - n]));
        assert(false);
    }
    let (at, r) = (heard_at(old, u, w, c), draw_ix(old.hist));
    lemma_log_dgram(log, e, log.len() as int, at, r, n as nat);
    assert(unit_ok(old, u, new)) by {
        reveal(went_on);
        reveal(crate::judged_run::unit_at);
    }
    lemma_led_order(old, u, new, c, at, r, n as nat);
    lemma_first_act(b, n, ys, ss, at, v);
    let k = lemma_log_only(log, e, log.len() as int, at, r, n as nat);
    assert(one_got(old.slots[c].q.log, log, k)) by {
        reveal(quictls::api_spec::tls_broke::unfed);
    }
    lemma_log_unsent(log, e, log.len() as int, at, r, n as nat);
    assert forall|t: int| v <= t < b.len() implies !((#[trigger] b[t]) is Sent) by {
        let i = t - n;
        assert(b.skip(n)[i] == b[t] && (ys + ss).len() == b.skip(n).len());
        if i < ys.len() {
            assert(!(ys[i] is Sent));
        } else {
            assert(is_said(ss[i - ys.len()]));
        }
    }
    k
}

/// What the slot's connection holds.
pub(crate) proof fn lemma_unit_rec(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        went_on(h, old, u, new, w, w2),
        w.who.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let o = old.slots[c].q.h3s.conn;
            o.rs is Some && o.now <= old.last_now && o.ld.now_state().clock <= old.last_now
        }),
        world_ok(old, w),
        unit_ok(old, u, new) && unit_turn(old, u),
        old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h),
        acts_as(w2, acts_next(old, u, new, w)),
{
    reveal(went_on);
    reveal(crate::judged_run::unit_at);
    reveal(crate::recs::recs_told);
    reveal(crate::recs::conn_rec);
    assert(crate::recs::conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now));
}

/// A datagram that the slot takes in is from the one address.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_from_home(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, x: Addr)
    requires
        u is Datagram,
        hears(old, u, new, c),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h),
        acts_as(w2, acts_next(old, u, new, w)),
        world_ok(old, w),
        w.who.contains_key(c) && w.who[c] == j,
        stayed(h, w2, j, x),
    ensures
        u->Datagram_from == x,
{
    let n = old.hist.len() as int;
    reveal(hears);
    reveal(stayed);
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
    assert(new.hist[n] == h[n]);
    assert(w2.owner.contains_key(n) && w2.owner[n] == j);
}

/// A life that stayed after a unit had stayed before it.
pub(crate) proof fn lemma_went_stayed(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        went_on(h, old, u, new, w, w2),
        0 <= j < w.ls.len(),
        stayed(h, w2, j, x),
    ensures
        stayed(h, w, j, x),
{
    assert(world_ok(old, w) && grows(w.ls, w2.ls) && acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(went_on);
        reveal(crate::judged_run::unit_at);
    }
    lemma_stayed_back(h, old, u, new, w, w2, j, x);
}

/// The unit that ended the connection of slot `c`, of life `j`, by the life's last packet: the first act of the unit is of it.
#[verifier::spinoff_prover]
proof fn lemma_unit_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, j: int,
    x: Addr, v: int)
    requires
        went_on(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        quictls::api_spec::tls_broke::unbroken(old.slots[c].q),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        l.tp == w.ls[j].tp,
        counts_seen(h, cfg, l, fs[j], old.slots[c], old.last_now, x),
        homebody(h, w2.ls[j].acts, x),
        stayed(h, w2, j, x),
        took_far(w2.ls[j].acts, v),
        w.ls[j].acts.len() <= v,
        pkts_told(new.slots[c].q),
        crate::slot_paths::slot_on_paths(new.slots[c]),
        new.slots[c].addrs.contains_key(0),
    ensures
        v == w.ls[j].acts.len(),
        !(u is Observe),
        forall|t: int| v <= t < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[t]) is Sent),
        first_ended(h, cfg, l, fs[j], moved(fs[j], w2.ls[j].acts[v]), old.slots[c], new.slots[c], old.last_now),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    lemma_unit_rec(h, old, u, new, w, w2, c);
    assert(!(u is Observe));
    let k = lemma_unit_entry(h, old, u, new, w, w2, c, j, v);
    let y = moved(fs[j], w2.ls[j].acts[v]);
    assert(home_act(h, y, x)) by {
        reveal(homebody);
        assert(home_act(h, w2.ls[j].acts[v], x));
    }
    lemma_home_skip(h, w2.ls[j].acts, w.ls[j].acts.len() as int, x);
    assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int) == w.ls[j].acts);
    lemma_went_stayed(h, old, u, new, w, w2, j, x);
    lemma_before_unit(h, cfg, l, old, w, fs, c, x);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            lemma_from_home(h, old, u, new, w, w2, c, j, x);
            assert(delivered(old, c, d, from, now, rnd, new)) by {
                reveal(hears);
            }
            lemma_unit_call(h, cfg, l, fs[j], y, old, c, d, from, now, rnd, new, x, k);
        },
        Unit::Pump { now, rnd } => {
            assert(pumped(old, u, new).0 == c) by {
                reveal(hears);
            }
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            crate::heard_step::lemma_pump_rx(s.q, now, rnd, n.q, ev, prog);
            lemma_pump_fed(s.q, now, rnd, n.q, ev, prog, k);
        },
        _ => {
            reveal(hears);
        },
    }
}

/// The datagram's call.
#[verifier::spinoff_prover]
proof fn lemma_unit_call(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand,
    new: SpecServer, x: Addr, k: int)
    requires
        delivered(old, c, d, from, now, rnd, new),
        from == x,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        quictls::api_spec::tls_broke::unbroken(old.slots[c].q),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        one_got(old.slots[c].q.log, new.slots[c].q.log, k),
        y is Opened && y->Opened_p == new.slots[c].q.log[k]->Got_p,
        home_act(h, y, x),
        counts_seen(h, cfg, l, q, old.slots[c], now, x),
        old.slots[c].q.h3s.conn.now <= now && old.slots[c].q.h3s.conn.ld.now_state().clock <= now,
        old.slots[c].q.h3s.conn.rs is Some,
        old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
        pkts_told(new.slots[c].q),
        crate::slot_paths::slot_on_paths(new.slots[c]),
        new.slots[c].addrs.contains_key(0),
    ensures
        first_ended(h, cfg, l, q, y, old.slots[c], new.slots[c], now),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
    assert(path == 0) by {
        reveal(counts_seen);
        reveal(home_slot);
        assert(one_addr(s.addrs, 0, x));
        assert(s.addrs.contains_key(0));
    }
    lemma_slot_first(h, cfg, l, q, y, s, n, d, rnd, ev, now, x, k);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Unit `m` ended the connection of slot `c` for the last packet that life `j` took, and it took it itself.
#[verifier::opaque]
pub open spec fn ended_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, y: Act) -> bool {
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    &&& w1.who.contains_key(c) && w1.who[c] == j
    &&& w.ls[j].acts.len() < w1.ls[j].acts.len() && xs[0] == y
    &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
    &&& whole_of(run, units, m)[j].len() > 0 && time_of(h, whole_of(run, units, m)[j]) == run[m].last_now
    &&& after_first(whole_of(run, units, m + 1)[j], whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], y))
    &&& run[m + 1].last_now == run[m].last_now
    &&& !(units[m] is Observe)
    &&& first_ended(h, cfg, l, whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], y), run[m].slots[c], run[m + 1].slots[c], run[m].last_now)
}

proof fn lemma_like_told(h: Seq<Ev>, s: SpecServer, l: Life, q: SpecQuicServer)
    requires
        crate::client_reset::life_like(h, s, l, q),
    ensures
        pkts_told(q),
{
    reveal(crate::client_reset::life_like);
}

/// The slot at the view after unit `m`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].addrs.contains_key(0),
        led_of(run, units, m + 1).0.who.contains_key(c),
    ensures
        pkts_told(run[m + 1].slots[c].q),
        crate::slot_paths::slot_on_paths(run[m + 1].slots[c]),
        run[m + 1].slots[c].addrs.contains_key(0),
        run[m].cfg == cfg,
{
    hide(server_ok_run);
    crate::client_reset::lemma_view_told(h, cfg, run, units, m + 1, c);
    lemma_like_told(h, run[m + 1], led_of(run, units, m + 1).0.ls[led_of(run, units, m + 1).0.who[c]], run[m + 1].slots[c].q);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
    reveal(crate::slot_paths::slots_on_paths);
    assert(unit_ok(run[m], units[m], run[m + 1]));
    lemma_zero_kept(run[m], units[m], run[m + 1], c);
    crate::compose::lemma_run_cfg(h, cfg, run, units, m);
}

/// The unit that took the first packet past the view did not end the life with a transmit: all that a transmit adds is a datagram sent.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_goes_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        led_of(run, units, m).0.ls[j].acts.len() <= v < led_of(run, units, m + 1).0.ls[j].acts.len(),
        !(led_of(run, units, m + 1).0.ls[j].acts[v] is Sent),
    ensures
        !crate::judged_run::ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
{
    hide(server_ok_run);
    if units[m] is Transmit {
        crate::home_end::lemma_transmit_acts(h, cfg, run, units, m, j);
    }
}

/// A slot's connection is closed for no reason its record does not show (`unbroken`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_unbroken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
    ensures
        quictls::api_spec::tls_broke::unbroken(run[m].slots[c].q),
{
    hide(server_ok_run);
    hide(led_of);
    crate::why_run::lemma_led_known(h, cfg, run, units, m);
    lemma_led_unbroken(run[m], led_of(run, units, m).0, c);
}

proof fn lemma_led_unbroken(s: SpecServer, w: World, c: ConnId)
    requires
        crate::why_run::all_led(s, w),
        w.who.contains_key(c),
    ensures
        quictls::api_spec::tls_broke::unbroken(s.slots[c].q),
{
    hide(quictls::api_spec::tls_broke::unbroken);
    reveal(crate::why_run::all_led);
    assert(crate::why_run::led_ok(w.ls[w.who[c]], s.slots[c].q));
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let (a, fs) = (led_of(run, units, i).0.ls[j].acts, whole_of(run, units, m));
            &&& 0 <= m && w1.who.contains_key(c) && w1.who[c] == j && 0 <= j < w1.ls.len()
            &&& v == w.ls[j].acts.len() && 0 < v < w1.ls[j].acts.len() && w1.ls[j].acts.is_prefix_of(a)
            &&& run[m + 1].slots.contains_key(c)
            &&& m < units.len() && j < w.ls.len() && !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
            &&& !(units[m] is Observe)
            &&& forall|t: int| v <= t < w1.ls[j].acts.len() ==> !((#[trigger] w1.ls[j].acts[t]) is Sent)
            &&& first_ended(h, cfg, ls[j], fs[j], moved(fs[j], w1.ls[j].acts[v]), run[m].slots[c], run[m + 1].slots[c], run[m].last_now)
            &&& time_of(h, fs[j]) == run[m].last_now
        }),
{
    hide(server_ok_run);
    let (w, w1, a) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, led_of(run, units, i).0.ls[j].acts);
    let (n, fs) = (units.len() as int, whole_of(run, units, m));
    lemma_ender_begins(h, cfg, run, units, m, i, c, v);
    reveal(ender_life);
    lemma_took_first_acts(w1.ls[j].acts, a, v);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_stayed_at(h, cfg, run, units, ls, m, n, j, x);
    lemma_led_heard(h, cfg, run, units, m + 1);
    lemma_stayed_at(h, cfg, run, units, ls, m + 1, n, j, x);
    lemma_read_counts(h, cfg, run, units, ls, m, c, x);
    lemma_counts_told(h, cfg, ls[j], fs[j], run[m].slots[c], run[m].last_now, x);
    lemma_slot_after(h, cfg, run, units, m, c);
    lemma_seen_at(h, cfg, run, units, m);
    assert(homebody(h, w1.ls[j].acts, x)) by {
        reveal(stayed);
    }
    assert(ls[j].tp == w.ls[j].tp);
    lemma_slot_unbroken(h, cfg, run, units, m, c);
    lemma_unit_first(h, cfg, ls[j], run[m], units[m], run[m + 1], w, w1, fs, c, j, x, v);
    assert(w.ls[j].acts.len() > 0);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        ended_first(h, cfg, run, units, ls[j], m, c, j, led_of(run, units, i).0.ls[j].acts[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
{
    hide(server_ok_run);
    let a = led_of(run, units, i).0.ls[j].acts;
    lemma_run_unit(h, cfg, run, units, ls, m, i, c, j, x, v);
    assert(a[v] is Opened);
    lemma_run_said(h, cfg, run, units, ls[j], m, c, j, a, v);
}

/// ... from what the unit is.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            &&& w1.who.contains_key(c) && w1.who[c] == j
            &&& 0 <= j < w.ls.len() && j < w1.ls.len() && 0 < v == w.ls[j].acts.len() && v < w1.ls[j].acts.len()
            &&& w1.ls[j].acts.is_prefix_of(a) && a[v] is Opened
            &&& forall|t: int| v <= t < w1.ls[j].acts.len() ==> !((#[trigger] w1.ls[j].acts[t]) is Sent)
        }),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(units[m] is Observe),
        first_ended(h, cfg, l, whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], led_of(run, units, m + 1).0.ls[j].acts[v]), run[m].slots[c],
            run[m + 1].slots[c], run[m].last_now),
        time_of(h, whole_of(run, units, m)[j]) == run[m].last_now,
    ensures
        ended_first(h, cfg, run, units, l, m, c, j, a[v]),
{
    hide(server_ok_run);
    lemma_first_goes_on(h, cfg, run, units, m, j, v);
    assert(led_of(run, units, m + 1).0.ls[j].acts[v] == a[v]);
    lemma_ender_first(h, cfg, run, units, m, c, j, v);
    lemma_unit_of(h, cfg, run, units, m);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
    lemma_first_say(h, cfg, run, units, l, m, c, j, a, v);
}

/// The unit took the first packet past the view and ended the connection for it: the packet's act stands right after the acts there were.
#[verifier::spinoff_prover]
proof fn lemma_first_woven(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        v == led_of(run, units, m).0.ls[j].acts.len() && v < led_of(run, units, m + 1).0.ls[j].acts.len(),
        led_of(run, units, m + 1).0.ls[j].acts[v] is Opened,
        forall|t: int| v <= t < led_of(run, units, m + 1).0.ls[j].acts.len() ==> !((#[trigger] led_of(run, units, m + 1).0.ls[j].acts[t]) is Sent),
        whole_of(run, units, m)[j].len() > 0,
        !ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
        !cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j) ==> whole_of(run, units, m + 1)[j] == put_all(
            whole_of(run, units, m)[j],
            led_of(run, units, m + 1).0.ls[j].acts.skip(v),
        ),
        cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j) ==> ({
            let (now, e) = (units[m]->Datagram_now, run[m].slots[c].q.h3s.conn.ld);
            &&& cut_there(run[m], now, run[m + 1], c)
            &&& whole_of(run, units, m + 1)[j] == woven(cut_ld(run[m], now, run[m + 1], c), run[m + 1].slots[c].addrs, false, e.steps.len() as int,
                whole_of(run, units, m)[j], led_of(run, units, m + 1).0.ls[j].acts.skip(v))
        }),
    ensures
        after_first(whole_of(run, units, m + 1)[j], whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], led_of(run, units, m + 1).0.ls[j].acts[v])),
{
    hide(server_ok_run);
    let b = led_of(run, units, m + 1).0.ls[j].acts;
    let (q, xs) = (whole_of(run, units, m)[j], b.skip(v));
    assert(xs[0] == b[v]);
    assert forall|t: int| 0 <= t < xs.len() implies !((#[trigger] xs[t]) is Sent) by {
        assert(xs[t] == b[v + t]);
    }
    if cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j) {
        let now = units[m]->Datagram_now;
        let e = run[m].slots[c].q.h3s.conn.ld;
        lemma_cut_lead(run[m], now, run[m + 1], c);
        lemma_woven_first(e, cut_ld(run[m], now, run[m + 1], c), run[m + 1].slots[c].addrs, q, xs);
    } else {
        lemma_put_first(q, xs);
        reveal(after_first);
    }
}

/// Of the unit that ended the connection for the first packet past the view.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ender_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 < v == led_of(run, units, m).0.ls[j].acts.len() && v < led_of(run, units, m + 1).0.ls[j].acts.len(),
        led_of(run, units, m + 1).0.ls[j].acts[v] is Opened,
        forall|t: int| v <= t < led_of(run, units, m + 1).0.ls[j].acts.len() ==> !((#[trigger] led_of(run, units, m + 1).0.ls[j].acts[t]) is Sent),
        !ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
    ensures
        whole_of(run, units, m)[j].len() > 0,
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        after_first(whole_of(run, units, m + 1)[j], whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], led_of(run, units, m + 1).0.ls[j].acts[v])),
{
    hide(server_ok_run);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    lemma_first_woven(h, cfg, run, units, m, c, j, v);
}

pub(crate) proof fn lemma_first_say(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int)
    requires
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            &&& w1.who.contains_key(c) && w1.who[c] == j
            &&& w1.ls[j].acts.is_prefix_of(a) && v == w.ls[j].acts.len() && v < w1.ls[j].acts.len()
            &&& forall|t: int| v <= t < w1.ls[j].acts.len() ==> !((#[trigger] w1.ls[j].acts[t]) is Sent)
            &&& after_first(whole_of(run, units, m + 1)[j], whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], w1.ls[j].acts[v]))
            &&& first_ended(h, cfg, l, whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], w1.ls[j].acts[v]), run[m].slots[c], run[m
                + 1].slots[c], run[m].last_now)
        }),
        whole_of(run, units, m)[j].len() > 0 && time_of(h, whole_of(run, units, m)[j]) == run[m].last_now,
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Observe),
    ensures
        ended_first(h, cfg, run, units, l, m, c, j, a[v]),
{
    let b = led_of(run, units, m + 1).0.ls[j].acts;
    assert(a[v] == b[v] && b.skip(v)[0] == b[v]);
    assert forall|t: int| 0 <= t < b.skip(v).len() implies !((#[trigger] b.skip(v)[t]) is Sent) by {
        assert(b.skip(v)[t] == b[v + t]);
    }
    reveal(ended_first);
}

// =====================================================================================================================
// The drop
// =====================================================================================================================

/// The first of the acts put after `q`.
pub(crate) proof fn lemma_put_first(q: Seq<Act>, xs: Seq<Act>)
    requires
        xs.len() > 0,
        !is_rec(xs[0]),
        forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent),
    ensures
        q.len() < put_all(q, xs).len(),
        put_all(q, xs).take(q.len() as int + 1) == q.push(moved(q, xs[0])),
        forall|t: int| q.len() < t < put_all(q, xs).len() ==> !((#[trigger] put_all(q, xs)[t]) is Sent),
    decreases xs.len(),
{
    let ys = xs.drop_last();
    let (f, g) = (put_all(q, ys), put_all(q, xs));
    if ys.len() == 0 {
        assert(f == q);
        assert(g == q.push(moved(q, xs[0])));
        assert(g.take(q.len() as int + 1) =~= g);
    } else {
        lemma_put_first(q, ys);
        assert(!(xs.last() is Sent));
        assert(g.take(q.len() as int + 1) =~= f.take(q.len() as int + 1));
    }
}

/// Two places of one sequence with as much before them are one place.
pub(crate) proof fn lemma_place_same(g: Seq<Act>, s: int, t: int)
    requires
        0 <= s < g.len() && 0 <= t < g.len(),
        !is_rec(g[s]) && !is_rec(g[t]),
        strip(g.take(s)) == strip(g.take(t)),
    ensures
        s == t,
{
    if s < t {
        lemma_place_order(g, g, s, t, t, t);
    } else if t < s {
        lemma_place_order(g, g, t, s, s, s);
    }
}

/// `lasted_for`, over its parts: `f` are the acts after the unit, `q` those before it, `e` all of them.
pub(crate) proof fn lemma_lasted_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, z: Act, f: Seq<Act>, e: Seq<Act>, s: int, t: u64, p: u64, now: u64)
    requires
        q.len() > 0 && time_of(h, q) == t,
        z is Opened,
        after_first(f, q, moved(q, z)),
        f.len() <= e.len(),
        e.take(f.len() as int) == f,
        s == q.len(),
        p == u64::MAX || 3 * p >= ended_for(h, cfg, l, q.push(moved(q, z)), false),
        t + 3 * p <= now,
        time_of(h, e) == now,
        unproved(e) || crate::gone_tied::tied(h, e, f.len() as int, t),
    ensures
        lasted_for(h, cfg, l, e, s + 1),
        p == u64::MAX || 3 * p >= kept_for(h, cfg, l, q.push(moved(q, z)), false) ==> lasted_whole(h, cfg, l, e, s + 1),
{
    reveal(after_first);
    let y = moved(q, z);
    assert(e.take(s + 1) =~= f.take(s + 1));
    assert forall|i: int| s + 1 <= i < f.len() implies !((#[trigger] e[i]) is Sent) by {
        assert(e[i] == f[i]);
    }
    assert(q.push(y).drop_last() =~= q);
    assert(time_of(h, q.push(y)) == t);
    if !unproved(e) {
        lemma_tied_more(h, e, s + 1, f.len() as int, t);
        reveal(crate::gone_tied::tied);
    }
}

/// No datagram is sent by the acts between.
proof fn lemma_tied_more(h: Seq<Ev>, e: Seq<Act>, n: int, k: int, t: u64)
    requires
        crate::gone_tied::tied(h, e, k, t),
        0 <= n <= k <= e.len(),
        forall|i: int| n <= i < k ==> !((#[trigger] e[i]) is Sent),
    ensures
        crate::gone_tied::tied(h, e, n, t),
{
    reveal(crate::gone_tied::tied);
}

/// The packet's place among the whole acts.
pub(crate) proof fn lemma_first_place(q: Seq<Act>, z: Act, f: Seq<Act>, e: Seq<Act>, a0: Seq<Act>, s: int)
    requires
        z is Opened,
        after_first(f, q, moved(q, z)),
        f.len() <= e.len(),
        e.take(f.len() as int) == f,
        strip(q) == strip(a0),
        0 <= s < e.len() && e[s] is Opened,
        strip(e.take(s)) == strip(a0),
    ensures
        s == q.len(),
{
    reveal(after_first);
    let t = q.len() as int;
    assert(e.take(t) =~= f.take(t + 1).take(t));
    assert(f.take(t + 1).take(t) =~= q);
    assert(e[t] == f.take(t + 1)[t]);
    lemma_place_same(e, s, t);
}

/// Born and ended by one datagram, its last packet is not that datagram's first.
pub(crate) proof fn lemma_not_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        took_far(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            a[0] is Opened || a[0] is Refused
        }),
    ensures
        run[m].slots.contains_key(c),
{
    hide(server_ok_run);
    if !run[m].slots.contains_key(c) {
        let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
        let ss = lemma_born_shut(h, cfg, run, units, m, i, c, v);
        let log = run[m + 1].slots[c].q.log;
        let (at, r) = (run[m].hist.len() as int, draw_ix(run[m].hist));
        let ys = log_acts(log, 1, log.len() as int, at, r, 0);
        lemma_log_dgram(log, 1, log.len() as int, at, r, 0);
        let b = ys + ss;
        assert(a[v] == b[v] && a[0] == b[0]);
        assert(v < ys.len()) by {
            if v >= ys.len() {
                assert(is_said(ss[v - ys.len()]));
            }
        }
        assert(b[v] == ys[v] && b[0] == ys[0]);
        assert(dgram_of(a[0]) == dgram_of(a[v]));
    }
}

/// Unit `m`, a datagram or a pump, ended the connection of slot `c`.
pub open spec fn ended_by(run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId) -> bool {
    &&& !(units[m] is Observe)
    &&& ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, false)
}

/// ... as `ended_first` says.
pub(crate) proof fn lemma_ended_by(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, y: Act)
    requires
        ended_first(h, cfg, run, units, l, m, c, j, y),
    ensures
        ended_by(run, units, m, c),
{
    reveal(ended_first);
    reveal(first_ended);
}

/// The period of the connection that unit `m` ended for the last packet, at view `i`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        ended_by(run, units, m, c),
        !(quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) && quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn)),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(run[m], units[m], run[m + 1], c),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[i].hist, run[i].last_now,
            crate::gone_kept::drained(since_to(run, units, i, c, Some(end_of(run, m, c)), None)), run[i].slots[c].q.h3s.conn),
{
    lemma_over(h, cfg, run, units, m, c);
    lemma_over(h, cfg, run, units, m + 1, c);
    assert(unit_ok(run[m], units[m], run[m + 1]));
    assert(!(units[m] is Observe) && ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, times_out(
        run[m],
        units[m],
        run[m + 1],
        c,
    ))) by {
        reveal(ended_in);
    }
    lemma_kept_first(run, units, m, c);
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
}

/// `lemma_first_kept` of a unit that did not forget the connection at once, whatever its packet asked.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_kept_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, i: int, c: ConnId, j: int, y: Act)
    requires
        run_ok(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        ended_first(h, cfg, run, units, l, m, c, j, y),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[i].hist, run[i].last_now,
            crate::gone_kept::drained(since_to(run, units, i, c, Some(end_of(run, m, c)), None)), run[i].slots[c].q.h3s.conn),
{
    lemma_over(h, cfg, run, units, m, c);
    lemma_over(h, cfg, run, units, m + 1, c);
    assert(unit_ok(run[m], units[m], run[m + 1]));
    assert(!(units[m] is Observe) && ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, times_out(
        run[m],
        units[m],
        run[m + 1],
        c,
    ))) by {
        reveal(ended_first);
        reveal(first_ended);
        reveal(ended_in);
    }
    crate::gone_kept::lemma_kept_first_open(run, units, m, c);
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
}


/// It was kept for three times its PTO.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int, b: Seq<Act>, g: Seq<Act>,
    v: int, s: int)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        ended_first(h, cfg, run, units, l, m, c, j, b.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(b.drop_last()),
        strip(whole_of(run, units, m)[j]) == strip(led_of(run, units, m).0.ls[j].acts),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        moved_about(h, ts[j]) ==> !held_in(run, units, m + 1, i, c),
        end_of(run, m, c) <= run[i].last_now,
        b.drop_last()[v] is Opened,
        0 <= s < g.len() - 1 && g[s] is Opened,
        strip(b.drop_last().take(v)) == strip(g.drop_last().take(s)),
    ensures
        lasted_for(h, cfg, l, g.drop_last(), s + 1),
        whole_closing(run[m + 1].slots[c].q.h3s.conn) ==> lasted_whole(h, cfg, l, g.drop_last(), s + 1),
{
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (a, e, q, f) = (b.drop_last(), g.drop_last(), whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let xs = w1.ls[j].acts.skip(v);
    reveal(ended_first);
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, b, g);
    assert(a.take(v) =~= w.ls[j].acts);
    assert(xs[0] == b.drop_last()[v]);
    lemma_first_place(q, xs[0], f, e, w.ls[j].acts, s);
    assert(run[m + 1].slots[c].q.h3s.conn.v_pto_spec() == u64::MAX || 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= ended_for(
        h,
        cfg,
        l,
        q.push(moved(q, xs[0])),
        false,
    )) by {
        reveal(first_ended);
    }
    if whole_closing(run[m + 1].slots[c].q.h3s.conn) {
        assert(run[m + 1].slots[c].q.h3s.conn.v_pto_spec() == u64::MAX || 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= kept_for(
            h,
            cfg,
            l,
            q.push(moved(q, xs[0])),
            false,
        )) by {
            reveal(first_ended);
        }
    }
    lemma_lasted_for(h, cfg, l, q, xs[0], f, e, s, run[m].last_now, run[m + 1].slots[c].q.h3s.conn.v_pto_spec(), run[i].last_now);
}

/// `lemma_first_lasts` where nothing went out after the packet: whatever the client's addresses, and a close held back or not.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_lasts_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int, b: Seq<Act>, g: Seq<Act>,
    v: int, s: int)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        ended_first(h, cfg, run, units, l, m, c, j, b.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(b.drop_last()),
        strip(whole_of(run, units, m)[j]) == strip(led_of(run, units, m).0.ls[j].acts),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        forall|v: int| s < v < g.drop_last().len() ==> !((#[trigger] g.drop_last()[v]) is Sent),
        end_of(run, m, c) <= run[i].last_now,
        b.drop_last()[v] is Opened,
        0 <= s < g.len() - 1 && g[s] is Opened,
        strip(b.drop_last().take(v)) == strip(g.drop_last().take(s)),
    ensures
        lasted_for(h, cfg, l, g.drop_last(), s + 1),
        whole_closing(run[m + 1].slots[c].q.h3s.conn) ==> lasted_whole(h, cfg, l, g.drop_last(), s + 1),
{
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (a, e, q, f) = (b.drop_last(), g.drop_last(), whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let xs = w1.ls[j].acts.skip(v);
    reveal(ended_first);
    crate::gone_lift::lemma_drop_side_quiet(h, cfg, run, units, ts, m, i, c, j, b, g);
    assert(a.take(v) =~= w.ls[j].acts);
    lemma_first_place(q, xs[0], f, e, w.ls[j].acts, s);
    assert(s < f.len()) by {
        reveal(after_first);
    }
    assert forall|v: int| f.len() <= v < e.len() implies !((#[trigger] e[v]) is Sent) by {
        assert(s < v);
    }
    assert(run[m + 1].slots[c].q.h3s.conn.v_pto_spec() == u64::MAX || 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= ended_for(
        h,
        cfg,
        l,
        q.push(moved(q, xs[0])),
        false,
    )) by {
        reveal(first_ended);
    }
    if whole_closing(run[m + 1].slots[c].q.h3s.conn) {
        assert(run[m + 1].slots[c].q.h3s.conn.v_pto_spec() == u64::MAX || 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= kept_for(
            h,
            cfg,
            l,
            q.push(moved(q, xs[0])),
            false,
        )) by {
            reveal(first_ended);
        }
    }
    lemma_lasted_for(h, cfg, l, q, xs[0], f, e, s, run[m].last_now, run[m + 1].slots[c].q.h3s.conn.v_pto_spec(), run[i].last_now);
}


/// The acts before the unit, and whole.
pub(crate) proof fn lemma_first_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        0 <= v < led_of(run, units, i).0.ls[j].acts.len() && live_act(led_of(run, units, i).0.ls[j].acts[v]),
    ensures
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        strip(whole_of(run, units, m)[j]) == strip(led_of(run, units, m).0.ls[j].acts),
{
    hide(server_ok_run);
    lemma_ender_begins(h, cfg, run, units, m, i, c, v);
    reveal(ender_life);
    lemma_went_grows(h, run[m], units[m], run[m + 1], led_of(run, units, m).0, led_of(run, units, m + 1).0);
    assert(life_grows(led_of(run, units, m).0.ls[j], led_of(run, units, m + 1).0.ls[j]));
    lemma_wholes_upto(h, cfg, run, units, m, m);
    assert(strip(whole_of(run, units, m)[j]) == strip(led_of(run, units, m).0.ls[j].acts)) by {
        reveal(wholes);
    }
}

/// What `gone_took` says of the acts `a` of life `l`, whose state went, and of its last packet, act `s`.
pub open spec fn took_or_why(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    lasted_for(h, cfg, l, a, s + 1) && (closed_whole(h, a) ==> lasted_whole(h, cfg, l, a, s + 1)) || kept_or_why(h, cfg, l, a)
}

/// `gone_took`, but that a packet which has us retire IDs is no excuse at one address, and that after a close of ours with an application's error,
/// or for the AEAD's limits, the wait was for three times the PTO that the whole packet left.
pub open spec fn took_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    l.acts.len() > 0 ==> (l.acts.last() is Gone ==> {
        let a = l.acts.drop_last();
        forall|s: int| #[trigger] took_far(a, s) ==> {
            ||| lasted_for(h, cfg, l, a, s + 1) && (closed_whole(h, a) ==> lasted_whole(h, cfg, l, a, s + 1))
            ||| exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)
            ||| exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n)
            ||| spent(h, cfg, l, a) && exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_ever(h, a)
        }
    })
}

/// It was kept as long as it had to be.
#[verifier::spinoff_prover]
proof fn lemma_took_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int, v: int,
    s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        took_far(ts[j].acts.drop_last(), v),
        took_far(ls[j].acts.drop_last(), s),
        strip(ts[j].acts.drop_last().take(v)) == strip(ls[j].acts.drop_last().take(s)),
        blank(ts[j].acts.drop_last()[v]) == blank(ls[j].acts.drop_last()[s]),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        ended_first(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(ts[j].acts.drop_last()),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        lasted_for(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1),
        closed_whole(h, ls[j].acts.drop_last()) ==> lasted_whole(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1),
{
    reveal(lift_from);
    lemma_told_run(h, cfg, run, units, ts);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    lemma_first_lasts(h, cfg, run, units, ts, ls[j], m, i, c, j, ts[j].acts, ls[j].acts, v, s);
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    if closed_whole(h, g) {
        lemma_blind_closed(h, a);
        lemma_blind_closed(h, g);
        assert(strip(a) == strip(g));
        if closed_app(h, g) {
            crate::gone_app::lemma_app_ended(h, cfg, run, units, m, i, c, j, a[v], ls[j], closed_by_us(h, g)->Some_0.1);
        } else {
            crate::gone_aead::lemma_aead_ended(h, cfg, run, units, m, i, c, j, a[v], ls[j]);
        }
    }
}

pub(crate) proof fn lemma_told_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ts),
    ensures
        server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units),
{
    reveal(run_told);
}

/// A timer closed it.
pub(crate) proof fn lemma_took_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, k: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        timed_slot(run, units, k, i, c),
    ensures
        exists|n: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
{
    reveal(lift_from);
    assert(tps_as(led_of(run, units, units.len() as int).0, ts));
    crate::gone_waited::lemma_timed_waited(h, cfg, run, units, ts, ls, k, i, c, x, ts[j].acts, ls[j].acts);
}

/// What `lift_from` says of the two sides of the life's acts.
pub(crate) proof fn lemma_lift_sides(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
    ensures
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ts[j].acts.drop_last() == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        strip(ts[j].acts.drop_last()) == strip(ls[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
{
    reveal(lift_from);
}

/// ... where its numbers did not close it at once.
#[verifier::spinoff_prover]
proof fn lemma_took_why_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        ended_by(run, units, m, c),
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(run[m], units[m], run[m + 1], c),
    ensures
        ({
            let g = ls[j].acts.drop_last();
            ||| end_of(run, m, c) <= run[i].last_now
            ||| asked_ever(h, g)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    reveal(lift_from);
    lemma_told_run(h, cfg, run, units, ts);
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    lemma_first_kept(h, cfg, run, units, m, i, c);
    assert(run[i].slots.contains_key(c) && server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::gone_told::lemma_who_back(h, cfg, run, units, i, i, c);
    crate::gone_lift::lemma_why_state(h, cfg, run, units, m, i, c, a);
    lemma_why_told(h, cfg, run, units, ts, m, i, c, a);
    lemma_why_blind(h, a, g, run[i].hist.len() as int);
}

/// Why its state went, of a connection with one path.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        ended_by(run, units, m, c),
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
    ensures
        ({
            let g = ls[j].acts.drop_last();
            ||| end_of(run, m, c) <= run[i].last_now
            ||| spent(h, cfg, ls[j], g) && exists|k: PacketKind| #[trigger] count_of(pkts(h, g), k) >= spent_count(k)
            ||| asked_ever(h, g)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    if run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed && !times_out(run[m], units[m], run[m + 1], c) {
        lemma_lift_sides(h, cfg, run, units, ts, ls, j, x, i, c);
        let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
        crate::gone_lift::lemma_dry_why(h, cfg, run, units, ts, m, i, c, a);
        lemma_why_blind(h, a, g, run[i].hist.len() as int);
        reveal(crate::gone_lift::lift_from);
        crate::blind_gone::lemma_rest_last(ts[j], ls[j]);
        crate::gone_pn::lemma_rest_is_spent(h, cfg, ts[j], ls[j], a, g);
    } else {
        lemma_took_why_told(h, cfg, run, units, ts, ls, j, x, i, c, m);
    }
}

/// A life whose connection unit `m` ended for the packet.
#[verifier::spinoff_prover]
proof fn lemma_took_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int, v: int,
    s: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        took_far(ts[j].acts.drop_last(), v),
        took_far(ls[j].acts.drop_last(), s),
        strip(ts[j].acts.drop_last().take(v)) == strip(ls[j].acts.drop_last().take(s)),
        blank(ts[j].acts.drop_last()[v]) == blank(ls[j].acts.drop_last()[s]),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
    ensures
        took_or_why(h, cfg, ls[j], ls[j].acts.drop_last(), s),
{
    lemma_took_run(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    lemma_unstranded(h, cfg, run, units, ts, ls, j, x, i, c, m);
    lemma_ended_by(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]);
    lemma_took_why(h, cfg, run, units, ts, ls, j, x, i, c, m);
    if spent(h, cfg, ls[j], ls[j].acts.drop_last()) && numbers_out(h, ls[j].acts.drop_last()) {
        return;
    }
    lemma_lift_sides(h, cfg, run, units, ts, ls, j, x, i, c);
    if end_of(run, m, c) <= run[i].last_now {
        lemma_took_lasts(h, cfg, run, units, ts, ls, j, x, i, c, m, v, s);
    } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        lemma_took_timed(h, cfg, run, units, ts, ls, j, x, i, c, k);
    }
}

/// A connection to one address has no second path, so retiring IDs never leaves it with none to send to (RFC 9000 §5.1.2).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unstranded(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
    ensures
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    crate::gone_home::lemma_unretired(h, cfg, run, units, ts, ls, j, x, i, c);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && i < units.len()) by {
        reveal(lift_from);
        reveal(run_told);
        reveal(server_ok_run);
    }
    assert(led_of(run, units, m + 1).0.who.contains_key(c) && stayed(h, led_of(run, units, m + 1).0, led_of(run, units, m + 1).0.who[c], x)) by {
        crate::gone_told::lemma_who_back(h, cfg, run, units, m + 1, i, c);
        reveal(lift_from);
        crate::gone_home::lemma_stayed_to(h, cfg, run, units, m + 1, units.len() as int, j, x);
    }
    crate::gone_home::lemma_one_path(h, cfg, run, units, m + 1, c, x);
}

/// The unit, of such a life.
proof fn lemma_took_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int, v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        took_far(ts[j].acts.drop_last(), v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
    ensures
        ended_first(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(ts[j].acts.drop_last()),
{
    reveal(lift_from);
    lemma_told_run(h, cfg, run, units, ts);
    lemma_run_first(h, cfg, run, units, ls, m, i, c, j, x, v);
}

/// Of the whole life of a connection to `x`: `ts` are the lives, `ls` the same whole.
pub proof fn lemma_lift_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        one_clock(h),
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
    ensures
        gone_took(h, cfg, ls[j]),
        took_whole(h, cfg, ls[j]),
{
    if ls[j].acts.len() > 0 && ls[j].acts.last() is Gone {
        let g = ls[j].acts.drop_last();
        assert forall|s: int| #[trigger] took_last(g, s) implies took_far(g, s) by {
            if just_fed(g, s) {
                let t = lemma_just_fed(g, s);
                let k = choose|k: int| t < k < s && (#[trigger] g[k]) is Sent;
                assert(is_rec(g[k]));
            }
        }
        let (i, c) = lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
        assert forall|s: int| #[trigger] took_far(g, s) implies took_or_why(h, cfg, ls[j], g, s) by {
            lemma_took_one(h, cfg, run, units, ts, ls, j, x, i, c, s);
        }
        assert(ls[j].acts.last() == (Act::Gone { at: run[i].hist.len() as int })) by {
            reveal(lift_from);
        }
    }
}

/// One packet, the last.
#[verifier::spinoff_prover]
proof fn lemma_took_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, s: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        took_far(ls[j].acts.drop_last(), s),
    ensures
        took_or_why(h, cfg, ls[j], ls[j].acts.drop_last(), s),
{
    hide(server_ok_run);
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    assert(server_ok_run(h, cfg, run, units) && strip(a) == strip(g) && starts(g) && a == led_of(run, units, i).0.ls[j].acts && 0 <= i < units.len()
        && run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed && led_of(run, units, i).0.who.contains_key(c)
        && led_of(run, units, i).0.who[c] == j) by {
        reveal(lift_from);
        reveal(run_told);
    }
    let v = lemma_took_blind(a, g, s);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
    }
    lemma_not_born(h, cfg, run, units, m, i, c, v);
    if v < led_of(run, units, m).0.ls[j].acts.len() {
        lemma_kept_else(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    } else {
        lemma_took_else(h, cfg, run, units, ts, ls, j, x, i, c, m, v, s);
    }
}

} // verus!
