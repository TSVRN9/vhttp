//! A connection ended by a packet that was not the first of its datagram, the packets after the first with no ACK frame (RFC 9000 §12.2,
//! `closed_led`): as an ACK packet and a CONNECTION_CLOSE in one datagram. The call did all of the first packet's frames and nothing that
//! a later one decides (quictls `lemma_lead_heard`), so the closing or draining period has the round trip that the first packet left (RFC
//! 9000 §10.2, RFC 9002 §5), and the state that went was kept that long (`lemma_gone_led`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::critic::ended::lemma_upto_bounds;
use crate::exact::*;
use crate::fated::tp_is;
use crate::gone::*;
use crate::gone_closed::*;
use crate::gone_first::first_ended;
use crate::gone_first::*;
use crate::gone_idle::{clocked, lemma_still};
use crate::gone_kept::*;
use crate::gone_kept::heard_at;
use crate::gone_lift::*;
use crate::gone_told::*;
use crate::gone_tls::lemma_upto_low;
use crate::gone_took::{lemma_idle_rtt, lemma_left, lemma_left_kept};
use crate::gone_waited::lemma_three;
use crate::h3_told::is_said;
use crate::heard::*;
use crate::heard_step::act_of;
use crate::home::*;
use crate::home_ack::{lemma_quiet_rtt, one_addr};
use crate::home_fired::viewed;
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
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::homed;
use quic::api_spec::ld_run::{clamped, ld_ok, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_ran::ack_tp_in;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::tls_fold;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::api_spec::tls_broke::unfed;
#[cfg(verus_keep_ghost)]
use crate::gone_first::{fed_first_app, lemma_led_order};
use quictls::ends::*;
use quictls::glue::TlsCall;
use quictls::qsg::heard_lead::{deaf_after, deaf_frames, lemma_lead_heard};
use quictls::qsg::heard_one::{lemma_pump_fed, one_got};

verus! {

// =====================================================================================================================
// The shape
// =====================================================================================================================

/// The packet of act `x` has no ACK frame.
pub open spec fn ackless_act(x: Act) -> bool {
    x matches Act::Opened { p, .. } && forall|i: int| 0 <= i < p.frames.len() ==> !((#[trigger] p.frames[i]) is Ack)
}

/// Act `s` of `a` is the last packet taken, and act `n` before it the first of its datagram; all between are that datagram's
/// packets, those after the first with no ACK frame; and, if the first is a 1-RTT packet, a datagram of ours went out after any bytes for TLS
/// before. Bytes for TLS that no datagram followed excuse nothing before an Initial or a Handshake packet.
#[verifier::opaque]
pub open spec fn led_last(a: Seq<Act>, n: int, s: int) -> bool {
    &&& 0 < n < s < a.len() && !works_on(a, s + 1)
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
    &&& forall|i: int| 0 <= i < n && dgram_of(#[trigger] a[i]) is Some ==> dgram_of(a[i]) != dgram_of(a[n])
    &&& forall|i: int| n <= i <= s ==> (#[trigger] a[i]) is Opened && dgram_of(a[i]) == dgram_of(a[n])
    &&& forall|i: int| n < i <= s ==> ackless_act(#[trigger] a[i])
    &&& forall|i: int| 0 <= i < n && (#[trigger] a[i]) is Tls && a[n]->Opened_p.kind is OneRtt ==> exists|k: int| i < k < n && (#[trigger] a[k]) is Sent
}

/// The connection was ended by such a packet (`closed_by_packet` of one that is not its datagram's first).
pub open spec fn closed_led(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|n: int, s: int| #[trigger] led_close_at(h, cfg, l, a, at, n, s)
}

/// ... acts `n` to `s` of `a` are those packets.
pub open spec fn led_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, n: int, s: int) -> bool {
    &&& led_last(a, n, s) && ending(h, cfg, l, a.take(s + 1))
    &&& !(token_came(h, a, at) && !was_reset(a)) && !asked_ever(h, a)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)
    &&& forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i + 0))
}

// =====================================================================================================================
// The packets among the acts without recovery's
// =====================================================================================================================

/// What the lives' own acts `a` have of it: acts `v` to `u`.
#[verifier::opaque]
pub open spec fn led_blind(h: Seq<Ev>, a: Seq<Act>, v: int, u: int, x: Addr) -> bool {
    &&& 0 < v < u < a.len() && a[v] is Opened && a[u] is Opened && !works_on(a, u + 1)
    &&& forall|t: int| u < t < a.len() ==> !heard_act(#[trigger] a[t])
    &&& forall|t: int| 0 <= t < v && dgram_of(#[trigger] a[t]) is Some ==> dgram_of(a[t]) != dgram_of(a[v])
    &&& forall|t: int| 0 <= t < v && (#[trigger] a[t]) is Tls && a[v]->Opened_p.kind is OneRtt ==> exists|k: int| t < k < v && (#[trigger] a[k]) is Sent
    &&& forall|t: int| v <= t <= u && !is_rec(#[trigger] a[t]) ==> a[t] is Opened && dgram_of(a[t]) == dgram_of(a[v])
    &&& forall|t: int| v < t <= u && !is_rec(#[trigger] a[t]) ==> ackless_act(a[t])
}

/// One act of `g` before `n` in `a`'s terms.
proof fn lemma_back(a: Seq<Act>, g: Seq<Act>, v: int, n: int, t: int) -> (k: int)
    requires
        strip(a) == strip(g),
        0 <= n < g.len() && !is_rec(g[n]),
        0 <= v < a.len() && !is_rec(a[v]) && strip(a.take(v)) == strip(g.take(n)),
        0 <= t < a.len() && !is_rec(a[t]),
    ensures
        0 <= k < g.len() && !is_rec(g[k]) && blank(g[k]) == blank(a[t]),
        strip(g.take(k)) == strip(a.take(t)),
        t < v ==> k < n,
        t > v ==> k > n,
{
    let k = lemma_place(g, a, t);
    if t < v {
        lemma_place_order(g, a, t, v, k, n);
    }
    if t > v {
        lemma_place_order(g, a, v, t, n, k);
    }
    k
}

/// An act that is not loss recovery's makes what is without them longer.
proof fn lemma_strip_longer(a: Seq<Act>, i: int, j: int)
    requires
        0 <= i < j < a.len(),
        !is_rec(a[i]),
    ensures
        strip(a.take(i)).len() < strip(a.take(j)).len(),
    decreases j,
{
    reveal_with_fuel(strip, 1);
    assert(a.take(j).drop_last() =~= a.take(j - 1));
    assert(a.take(j).last() == a[j - 1]);
    if j > i + 1 {
        lemma_strip_longer(a, i, j - 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_led_blind(h: Seq<Ev>, a: Seq<Act>, g: Seq<Act>, n: int, s: int, x: Addr) -> (r: (int, int))
    requires
        strip(a) == strip(g),
        starts(g),
        led_last(g, n, s),
    ensures
        led_blind(h, a, r.0, r.1, x),
        0 <= r.0 < a.len() && a[r.0] is Opened,
        strip(a.take(r.0)) == strip(g.take(n)),
        blank(a[r.0]) == blank(g[n]),
{
    reveal(led_last);
    assert(g[n] is Opened && g[s] is Opened);
    let v = lemma_place(a, g, n);
    let u = lemma_place(a, g, s);
    lemma_place_order(a, g, n, s, v, u);
    assert forall|t: int| u < t < a.len() implies !live_act(#[trigger] a[t]) && !heard_act(a[t]) by {
        if live_act(a[t]) || heard_act(a[t]) {
            let k = lemma_back(a, g, u, s, t);
            assert(live_act(g[k]) || heard_act(g[k]));
            assert(works_on(g, s + 1) || heard_act(g[k]));
        }
    }
    assert forall|t: int| 0 <= t < v && dgram_of(#[trigger] a[t]) is Some implies dgram_of(a[t]) != dgram_of(a[v]) by {
        let k = lemma_back(a, g, v, n, t);
        assert(dgram_of(g[k]) is Some);
    }
    assert forall|t: int| 0 <= t < v && (#[trigger] a[t]) is Tls && a[v]->Opened_p.kind is OneRtt implies exists|k: int| t < k < v && (#[trigger] a[k]) is Sent by {
        let i = lemma_back(a, g, v, n, t);
        assert(blank(a[v]) == blank(g[n]));
        assert(g[i] is Tls && g[n]->Opened_p.kind is OneRtt);
        let k = choose|k: int| i < k < n && (#[trigger] g[k]) is Sent;
        let w = lemma_place(a, g, k);
        lemma_place_order(a, g, i, k, t, w);
        lemma_place_order(a, g, k, n, w, v);
        assert(a[w] is Sent);
    }
    assert forall|t: int| v <= t <= u && !is_rec(#[trigger] a[t]) implies a[t] is Opened && dgram_of(a[t]) == dgram_of(a[v]) && (v < t ==> ackless_act(a[t])) by {
        let k = lemma_back(a, g, v, n, t);
        if t == v {
            lemma_back_same(g, k, n, a, t);
        }
        if t < u {
            lemma_place_order(g, a, t, u, k, s);
        } else {
            lemma_back_same(g, k, s, a, t);
        }
        assert(n <= k <= s);
        assert(g[k] is Opened);
        if v < t {
            assert(ackless_act(g[k]));
        }
    }
    reveal(led_blind);
    assert(a[v] is Opened);
    assert(0 < v) by {
        if v == 0 {
            lemma_strip_longer(g, 0, n);
            reveal_with_fuel(strip, 1);
            assert(a.take(0) =~= Seq::<Act>::empty());
        }
    }
    (v, u)
}

/// Two acts of `g` with as much before them as `a` has before one are one.
proof fn lemma_back_same(g: Seq<Act>, k: int, n: int, a: Seq<Act>, t: int)
    requires
        0 <= k < g.len() && 0 <= n < g.len() && 0 <= t < a.len(),
        !is_rec(g[k]) && !is_rec(g[n]),
        strip(g.take(k)) == strip(a.take(t)),
        strip(g.take(n)) == strip(a.take(t)),
    ensures
        k == n,
{
    if k < n {
        lemma_strip_longer(g, k, n);
    } else if n < k {
        lemma_strip_longer(g, n, k);
    }
}

// =====================================================================================================================
// The log of the unit that took them
// =====================================================================================================================

/// The entry of the act `t` of a log's.
pub(crate) proof fn lemma_log_at(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, t: int) -> (e: int)
    requires
        0 <= n && k <= log.len(),
        0 <= t < log_acts(log, n, k, at, r, m).len(),
        log_acts(log, n, k, at, r, m)[t] is Opened,
    ensures
        n <= e < k,
        log[e] is Got,
        log_acts(log, n, e, at, r, m).len() == t,
        log_acts(log, n, k, at, r, m)[t] == act_of(log[e], at, r, seen_acts(log, n, log[e], m)),
    decreases k,
{
    let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
    if t < xs.len() {
        assert(ys[t] == xs[t]);
        lemma_log_at(log, n, k - 1, at, r, m, t)
    } else {
        k - 1
    }
}

/// The acts grow with the entries.
pub(crate) proof fn lemma_log_longer(log: Seq<TlsCall>, n: int, i: int, j: int, at: int, r: int, m: nat)
    requires
        0 <= n <= i <= j <= log.len(),
    ensures
        log_acts(log, n, i, at, r, m).len() <= log_acts(log, n, j, at, r, m).len(),
    decreases j - i,
{
    if i < j {
        lemma_log_longer(log, n, i, j - 1, at, r, m);
    }
}

/// The entries of the first of those packets and of a later one, and what the others are.
#[verifier::spinoff_prover]
proof fn lemma_log_led(log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, w: int, x: Addr, h: Seq<Ev>) -> (e: (int, int))
    requires
        0 <= n <= log.len(),
        ({
            let ys = log_acts(log, n, log.len() as int, at, r, m);
            &&& 0 < w < ys.len()
            &&& forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened
            &&& forall|t: int| 0 < t <= w ==> ackless_act(#[trigger] ys[t]) && home_act(h, ys[t], x)
            &&& forall|t: int| w < t < ys.len() ==> !heard_act(#[trigger] ys[t])
        }),
    ensures
        n <= e.0 < e.1 < log.len(),
        log[e.0] is Got && log[e.1] is Got,
        forall|v: int| n <= v < e.0 ==> !((#[trigger] log[v]) is Got),
        forall|v: int| n <= v < log.len() ==> !((#[trigger] log[v]) is Fed),
        deaf_after(log, e.0),
        log_acts(log, n, log.len() as int, at, r, m)[0] == act_of(log[e.0], at, r, seen_acts(log, n, log[e.0], m)),
{
    let len = log.len() as int;
    let ys = log_acts(log, n, len, at, r, m);
    let e0 = lemma_log_at(log, n, len, at, r, m, 0);
    let e1 = lemma_log_at(log, n, len, at, r, m, w);
    if e1 <= e0 {
        lemma_log_longer(log, n, e1, e0, at, r, m);
    }
    assert forall|v: int| n <= v < e0 implies !((#[trigger] log[v]) is Got) by {
        if log[v] is Got {
            lemma_acts_at(log, n, v, at, r, m, e0);
        }
    }
    assert forall|v: int| n <= v < len implies !((#[trigger] log[v]) is Fed) by {
        if log[v] is Fed {
            lemma_acts_at(log, n, v, at, r, m, len);
            let t = log_acts(log, n, v, at, r, m).len() as int;
            assert(ys[t] is Tls);
            assert(heard_act(ys[t]));
        }
    }
    assert forall|v: int| e0 < v < len && (#[trigger] log[v]) is Got implies deaf_frames(log[v]->Got_p.frames) by {
        lemma_acts_at(log, n, v, at, r, m, len);
        lemma_acts_at(log, n, e0, at, r, m, v);
        let t = log_acts(log, n, v, at, r, m).len() as int;
        assert(ys[t] == act_of(log[v], at, r, seen_acts(log, n, log[v], m)));
        assert(ys[t] is Opened);
        assert(heard_act(ys[t]));
        assert(0 < t <= w);
        assert(ackless_act(ys[t]) && home_act(h, ys[t], x));
        assert forall|i: int| 0 <= i < log[v]->Got_p.frames.len() implies !((#[trigger] log[v]->Got_p.frames[i]) is Ack) && !(log[v]->Got_p.frames[i] is PathResponse) by {
            assert(ys[t]->Opened_p == log[v]->Got_p);
        }
    }
    (e0, e1)
}

// =====================================================================================================================
// The call
// =====================================================================================================================

/// What the call left: `y` is the first packet, after the whole acts `q`.
#[verifier::opaque]
pub open spec fn led_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot) -> bool {
    let p = n.q.h3s.conn.v_pto_spec();
    p == u64::MAX || 3 * p >= kept_for(h, cfg, l, q.push(y), false)
}

#[verifier::spinoff_prover]
proof fn lemma_led_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, z: LdRun, now: u64, x: Addr, tp: quic::api::recovery::AckTp)
    requires
        y is Opened,
        home_act(h, y, x),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        s.q.h3s.conn.v_phase_spec() is Open,
        ld_frames(s.q.h3s.conn.ld, z, of_kind(y->Opened_p.kind, y->Opened_p.frames), now, tp),
        ld_idle(z, n.q.h3s.conn.ld),
        tp_is(h, cfg, l, q, tp),
        homed(n.q.h3s.conn.ld, 0),
        n.q.h3s.conn.hs.peer_tp == s.q.h3s.conn.hs.peer_tp,
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        quictls::api_spec::qs_gone::timer_told(s.q),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        led_pto(h, cfg, l, q, y, n),
{
    let (a, b) = (s.q.h3s.conn, n.q.h3s.conn);
    let (e, r) = (a.ld, b.ld);
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(crate::home_pto::seen_all(h, cfg, l, q, e, s.addrs, x) && sync(h, cfg, l, q, e.now_state(), 0, x) && q.len() > 0 && (q[0] is Opened
        || q[0] is Refused)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    assert(ld_ok(r)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    let (i, j) = (z.steps.len() as int, r.steps.len() as int);
    assert(ld_ok(z) && homed(z, 0) && z.now_state() == r.at(i) && 0 <= i <= j && forall|w: int| i <= w < j ==> no_frames((#[trigger] r.steps[w]).act)) by {
        reveal(ld_idle);
        lemma_prefix_run(z, r);
    }
    let c = y->Opened_p.frames.len() as int;
    assert(y->Opened_p.frames.take(c) =~= y->Opened_p.frames);
    lemma_left(h, cfg, l, q, y, c, e, z, s.addrs, x, now, tp);
    lemma_left_kept(h, cfg, l, q, y, c, e, z, x);
    lemma_idle_rtt(r, i, j);
    assert(r.at(j) == r.now_state());
    lemma_pto_tail(n);
    assert(b.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1)) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(b);
        reveal(counts_seen);
        reveal(home_slot);
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
    assert(homebody(h, q, x)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    lemma_whole_cut(h, cfg, l, q, y, x);
    reveal(led_pto);
}

/// A history that another goes on from by no frame is well formed with it.
proof fn lemma_prefix_run(z: LdRun, r: LdRun)
    requires
        ld_ok(r),
        homed(r, 0),
        z.first == r.first,
        z.steps.len() <= r.steps.len(),
        r.steps.take(z.steps.len() as int) == z.steps,
    ensures
        ld_ok(z),
        homed(z, 0),
        z.now_state() == r.at(z.steps.len() as int),
{
    reveal(ld_ok);
    let c = z.steps.len() as int;
    assert forall|i: int| 0 <= i <= c implies #[trigger] z.at(i) == r.at(i) by {
        if i > 0 {
            assert(z.steps[i - 1] == r.steps[i - 1]) by {
                assert(r.steps.take(c)[i - 1] == r.steps[i - 1]);
            }
        }
    }
    assert forall|i: int| 0 <= i < c implies quic::api_spec::ld_run::ready(z.steps.take(i), (#[trigger] z.steps[i]).act) && quic::api_spec::ld_run::ld_step(
        z.at(i), z.steps[i].act, z.steps[i].to) && quic::api_spec::ld_run::ld_fit(z.steps[i].to) by {
        assert(z.steps[i] == r.steps[i]) by {
            assert(r.steps.take(c)[i] == r.steps[i]);
        }
        assert(z.steps.take(i) =~= r.steps.take(i));
        assert(z.at(i) == r.at(i));
    }
    reveal(homed);
    assert forall|i: int| 0 <= i < c implies quic::api_spec::ld_path::homely((#[trigger] z.steps[i]).act, 0) by {
        assert(z.steps[i] == r.steps[i]) by {
            assert(r.steps.take(c)[i] == r.steps[i]);
        }
    }
    assert(z.now_state() == z.at(c));
}

/// Cut after all its frames, the packet is the packet.
proof fn lemma_whole_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, x: Addr)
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

/// The datagram's call.
#[verifier::spinoff_prover]
proof fn lemma_led_call(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>, now: u64,
    x: Addr, k: int, k2: int)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        !(n.q.h3s.conn.v_phase_spec() is Open),
        forall|i: int| s.q.log.len() <= i < n.q.log.len() ==> !((#[trigger] n.q.log[i]) is Fed),
        s.q.log.len() <= k < k2 < n.q.log.len(),
        n.q.log[k] is Got && n.q.log[k2] is Got,
        forall|v: int| s.q.log.len() <= v < k ==> !((#[trigger] n.q.log[v]) is Got),
        deaf_after(n.q.log, k),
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
        led_pto(h, cfg, l, q, y, n),
{
    crate::heard_step::lemma_receive_rx(s.q, d, 0, now, rnd, n.q, ev);
    assert(log_ext(s.q.log, n.q.log)) by {
        reveal(crate::heard_step::rx_stepped);
        reveal(quictls::api_spec::qs_heard::log_by);
    }
    assert(unfed(s.q.log, n.q.log)) by {
        reveal(unfed);
    }
    lemma_slot_log(h, cfg, l, q, s.q, n.q, d, rnd, ev, now, k);
    let z = lemma_lead_heard(s.q, d, 0, now, rnd, n.q, ev, k, k2);
    let seen = n.q.log[k]->Got_seen as int;
    assert(n.q.log.take(k).take(seen) =~= n.q.log.take(seen));
    let tp = ack_tp_in(n.q.log.take(seen));
    assert(quictls::qsg::heard_lead::quictls_tp(n.q.log.take(k), n.q.log[k]->Got_seen) == tp);
    lemma_slot_lone(h, cfg, l, q, s, now, x);
    lemma_first_homed(s.q, n.q, d, rnd, ev, now);
    lemma_led_pto(h, cfg, l, q, y, s, n, z, now, x, tp);
    lemma_first_ends(s.q, n.q, d, 0, rnd, ev, now);
    lemma_led_ended(h, cfg, l, q, y, s, n, now);
}

/// Kept for three times that PTO, it was kept for as long as the packet's cuts ask.
#[verifier::spinoff_prover]
proof fn lemma_led_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, now: u64)
    requires
        y is Opened,
        led_pto(h, cfg, l, q, y, n),
        ended_in(s.q.h3s.conn, n.q.h3s.conn, now, false),
    ensures
        first_ended(h, cfg, l, q, y, s, n, now),
{
    assert(q.push(y).last() == y);
    lemma_upto_low(h, cfg, l, q.push(y), y->Opened_p.frames.len());
    reveal(led_pto);
    reveal(first_ended);
}

// =====================================================================================================================
// The unit
// =====================================================================================================================

/// The acts of the unit that ended the connection by that datagram: the log's `ys`, which hold the packets `v` to `u` of the lives' `a`, and
/// what HTTP/3 did.
#[verifier::spinoff_prover]
proof fn lemma_led_shape(h: Seq<Ev>, old: SpecServer, unit: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, x: Addr, a: Seq<Act>, v: int, u: int)
    -> (ys: Seq<Act>)
    requires
        went_on(h, old, unit, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        homebody(h, w2.ls[j].acts, x),
        w2.ls[j].acts.is_prefix_of(a),
        led_blind(h, a, v, u, x),
        w.ls[j].acts.len() <= u,
        u < w2.ls[j].acts.len(),
    ensures
        !(unit is Observe),
        hears(old, unit, new, c),
        ys == log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, heard_at(old, unit, w, c), draw_ix(old.hist),
            w.ls[j].acts.len()),
        0 <= u - w.ls[j].acts.len() < ys.len(),
        unit is Datagram ==> v == w.ls[j].acts.len() && ys[0] == w2.ls[j].acts[v],
        v <= w.ls[j].acts.len() && v < u,
        forall|t: int| w.ls[j].acts.len() <= t < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[t]) is Sent),
        forall|t: int| 0 <= t <= u - w.ls[j].acts.len() ==> (#[trigger] ys[t]) is Opened,
        v == w.ls[j].acts.len() ==> forall|t: int| 0 < t <= u - w.ls[j].acts.len() ==> ackless_act(#[trigger] ys[t]),
        forall|t: int| u - w.ls[j].acts.len() < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
{
    lemma_unit_rec(h, old, unit, new, w, w2, c);
    assert(!(unit is Observe));
    let (ys, ss) = lemma_unit_parts(h, old, unit, new, w, w2, c, j);
    let (len, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
    let (e, log) = (old.slots[c].q.log.len() as int, new.slots[c].q.log);
    let (at, rd) = (heard_at(old, unit, w, c), draw_ix(old.hist));
    assert(u - len >= 0 && u < a.len() && a[u] is Opened && !is_rec(a[u]) && a[u] == b[u] && 0 < v < u) by {
        reveal(led_blind);
    }
    if !hears(old, unit, new, c) {
        lemma_led_said(a, b, ys, ss, len, u);
        assert(false);
    }
    lemma_log_dgram(log, e, log.len() as int, at, rd, len as nat);
    // a datagram of this unit is none that an earlier one took
    if v < len && unit is Datagram {
        assert(crate::recs::acts_in(old.hist, w.ls[j].acts)) by {
            reveal(went_on);
            reveal(crate::judged_run::unit_at);
            crate::recs::lemma_owned_in(old, w, j);
        }
        assert(a[v] == b[v] && w.ls[j].acts[v] == b[v] && a[v] is Opened) by {
            reveal(led_blind);
            assert(b.take(len)[v] == b[v]);
        }
        lemma_in_before(old.hist, w.ls[j].acts, v);
    }
    lemma_led_order(old, unit, new, c, at, rd, len as nat);
    lemma_led_acts(h, a, b, ys, ss, len, v, u, at, x);
    if unit is Datagram {
        assert(b.skip(len).len() == b.len() - len && (ys + ss).len() == ys.len() + ss.len());
        assert(b.skip(len)[0] == b[len] && (ys + ss)[0] == ys[0]);
    }
    ys
}

/// ... of the unit's acts `ys` and what HTTP/3 did, `ss`: the places of the packets, no datagram sent, all at the client's address.
#[verifier::spinoff_prover]
proof fn lemma_led_acts(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, ss: Seq<Act>, len: int, v: int, u: int, at: int, x: Addr)
    requires
        led_blind(h, a, v, u, x),
        b.is_prefix_of(a),
        0 <= len <= u < b.len(),
        b.skip(len) == ys + ss,
        forall|t: int| 0 <= t < ss.len() ==> is_said(#[trigger] ss[t]),
        forall|t: int| 0 <= t < ys.len() ==> (#[trigger] ys[t]) is Tls || dgram_of(ys[t]) == Some(at),
        homebody(h, b, x),
        fed_first_app(ys),
    ensures
        0 <= u - len < ys.len(),
        dgram_of(a[v]) == Some(at),
        v <= len && v < u,
        forall|t: int| len <= t < b.len() ==> !((#[trigger] b[t]) is Sent),
        forall|t: int| 0 <= t <= u - len ==> (#[trigger] ys[t]) is Opened,
        v == len ==> forall|t: int| 0 < t <= u - len ==> ackless_act(#[trigger] ys[t]),
        forall|t: int| u - len < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
{
    assert(0 < v < u) by {
        reveal(led_blind);
    }
    lemma_led_places(h, a, b, ys, ss, len, v, u, at, x);
    assert(b.skip(len).len() == b.len() - len && (ys + ss).len() == ys.len() + ss.len());
    assert forall|t: int| len <= t < b.len() implies !((#[trigger] b[t]) is Sent) by {
        lemma_led_unsent(b, ys, ss, len, at, t);
    }
    assert forall|t: int| 0 <= t < ys.len() implies home_act(h, #[trigger] ys[t], x) by {
        assert(b.skip(len)[t] == b[len + t] && (ys + ss)[t] == ys[t]);
        reveal(homebody);
        assert(home_act(h, b[len + t], x));
    }
}

/// The unit that ended the connection of slot `c`, of life `j`, by the life's last datagram, which it took: acts `v` to `u`.
#[verifier::spinoff_prover]
proof fn lemma_led_unit(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, unit: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, j: int,
    x: Addr, a: Seq<Act>, v: int, u: int)
    requires
        went_on(h, old, unit, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        l.tp == w.ls[j].tp,
        counts_seen(h, cfg, l, fs[j], old.slots[c], old.last_now, x),
        homebody(h, w2.ls[j].acts, x),
        stayed(h, w2, j, x),
        w2.ls[j].acts.is_prefix_of(a),
        led_blind(h, a, v, u, x),
        w.ls[j].acts.len() <= u,
        u < w2.ls[j].acts.len(),
        pkts_told(new.slots[c].q),
        crate::slot_paths::slot_on_paths(new.slots[c]),
        new.slots[c].addrs.contains_key(0),
    ensures
        v == w.ls[j].acts.len(),
        !(unit is Observe),
        forall|t: int| v <= t < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[t]) is Sent),
        first_ended(h, cfg, l, fs[j], moved(fs[j], w2.ls[j].acts[v]), old.slots[c], new.slots[c], old.last_now),
        led_pto(h, cfg, l, fs[j], moved(fs[j], w2.ls[j].acts[v]), new.slots[c]),
{
    let ys = lemma_led_shape(h, old, unit, new, w, w2, c, j, x, a, v, u);
    let (len, at, rd) = (w.ls[j].acts.len() as int, heard_at(old, unit, w, c), draw_ix(old.hist));
    match unit {
        Unit::Datagram { d, from, now, rnd } => {
            lemma_led_unit_dgram(h, cfg, l, old, unit, new, w, w2, fs, c, j, x, ys, at, rd, u - len);
        },
        Unit::Pump { now, rnd } => {
            assert(pumped(old, unit, new).0 == c && unit_ok(old, unit, new)) by {
                reveal(hears);
                lemma_unit_rec(h, old, unit, new, w, w2, c);
            }
            lemma_led_pump(old, unit, new, c, at, rd, len as nat, u - len);
        },
        _ => {
            reveal(hears);
        },
    }
}

/// ... of a datagram.
#[verifier::spinoff_prover]
proof fn lemma_led_unit_dgram(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, unit: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId,
    j: int, x: Addr, ys: Seq<Act>, at: int, rd: int, z: int)
    requires
        unit is Datagram,
        hears(old, unit, new, c),
        went_on(h, old, unit, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        l.tp == w.ls[j].tp,
        counts_seen(h, cfg, l, fs[j], old.slots[c], old.last_now, x),
        homebody(h, w2.ls[j].acts, x),
        stayed(h, w2, j, x),
        w.ls[j].acts.len() < w2.ls[j].acts.len(),
        0 < z < ys.len(),
        ys[0] == w2.ls[j].acts[w.ls[j].acts.len() as int],
        ys == log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, at, rd, w.ls[j].acts.len()),
        forall|t: int| 0 <= t <= z ==> (#[trigger] ys[t]) is Opened,
        forall|t: int| 0 < t <= z ==> ackless_act(#[trigger] ys[t]),
        forall|t: int| z < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        pkts_told(new.slots[c].q),
        crate::slot_paths::slot_on_paths(new.slots[c]),
        new.slots[c].addrs.contains_key(0),
    ensures
        first_ended(h, cfg, l, fs[j], moved(fs[j], w2.ls[j].acts[w.ls[j].acts.len() as int]), old.slots[c], new.slots[c], old.last_now),
        led_pto(h, cfg, l, fs[j], moved(fs[j], w2.ls[j].acts[w.ls[j].acts.len() as int]), new.slots[c]),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let (len, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
    lemma_unit_rec(h, old, unit, new, w, w2, c);
    match unit {
        Unit::Datagram { d, from, now, rnd } => {
            assert(delivered(old, c, d, from, now, rnd, new)) by {
                reveal(hears);
            }
            assert(s.q.log.len() <= n.q.log.len()) by {
                lemma_led_grew(s, d, from, now, rnd, n);
            }
            lemma_from_home(h, old, unit, new, w, w2, c, j, x);
            let y = moved(fs[j], b[len]);
            assert(home_act(h, y, x) && y is Opened && y->Opened_p == ys[0]->Opened_p) by {
                assert(home_act(h, ys[0], x) && ys[0] is Opened);
            }
            lemma_home_skip(h, b, len, x);
            assert(w.ls[j].acts.is_prefix_of(b) && b.take(len) =~= w.ls[j].acts) by {
                lemma_unit_parts(h, old, unit, new, w, w2, c, j);
            }
            lemma_went_stayed(h, old, unit, new, w, w2, j, x);
            lemma_before_unit(h, cfg, l, old, w, fs, c, x);
            lemma_led_dgram(h, cfg, l, fs[j], y, old, c, d, from, now, rnd, new, x, ys, at, rd, len as nat, z);
        },
        _ => {},
    }
}

/// The datagram's call: the log's acts `ys` begin with the first packet, `y` with the life's acts `q` before it, the closing one `z` after.
#[verifier::spinoff_prover]
proof fn lemma_led_dgram(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand,
    new: SpecServer, x: Addr, ys: Seq<Act>, at: int, rd: int, len: nat, z: int)
    requires
        delivered(old, c, d, from, now, rnd, new),
        from == x,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 < z < ys.len(),
        ys == log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, at, rd, len),
        old.slots[c].q.log.len() <= new.slots[c].q.log.len(),
        forall|t: int| 0 <= t <= z ==> (#[trigger] ys[t]) is Opened,
        forall|t: int| 0 < t <= z ==> ackless_act(#[trigger] ys[t]),
        forall|t: int| z < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        y is Opened && ys[0] is Opened && y->Opened_p == ys[0]->Opened_p,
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
        led_pto(h, cfg, l, q, y, new.slots[c]),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, log) = (s.q.log.len() as int, n.q.log);
    let (k, k2) = lemma_log_led(log, e, at, rd, len, z, x, h);
    assert(y->Opened_p == log[k]->Got_p);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
    assert(path == 0) by {
        reveal(counts_seen);
        reveal(home_slot);
        assert(one_addr(s.addrs, 0, x));
        assert(s.addrs.contains_key(0));
    }
    lemma_led_call(h, cfg, l, q, y, s, n, d, rnd, ev, now, x, k, k2);
}

/// A call's log goes on.
pub(crate) proof fn lemma_led_grew(s: SpecSlot, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, n: SpecSlot)
    requires
        exists|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev),
    ensures
        s.q.log.len() <= n.q.log.len(),
{
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
    crate::heard_step::lemma_receive_rx(s.q, d, path, now, rnd, n.q, ev);
    reveal(crate::heard_step::rx_stepped);
    reveal(quictls::api_spec::qs_heard::log_by);
    reveal(log_ext);
}

/// Nothing of what a unit that heard did is a datagram sent.
proof fn lemma_led_unsent(b: Seq<Act>, ys: Seq<Act>, ss: Seq<Act>, len: int, at: int, t: int)
    requires
        0 <= len <= t < b.len(),
        b.skip(len) == ys + ss,
        forall|k: int| 0 <= k < ss.len() ==> is_said(#[trigger] ss[k]),
        forall|k: int| 0 <= k < ys.len() ==> (#[trigger] ys[k]) is Tls || dgram_of(ys[k]) == Some(at),
    ensures
        !(b[t] is Sent),
{
    assert(b.skip(len)[t - len] == b[t] && (ys + ss).len() == b.len() - len);
    if t - len < ys.len() {
        assert((ys + ss)[t - len] == ys[t - len]);
    } else {
        assert((ys + ss)[t - len] == ss[t - len - ys.len()]);
        assert(is_said(ss[t - len - ys.len()]));
    }
}

/// The closing packet is not among what HTTP/3 did.
proof fn lemma_led_said(a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, ss: Seq<Act>, len: int, u: int)
    requires
        0 <= len <= u < b.len() && u < a.len(),
        b.skip(len) == ys + ss,
        forall|t: int| 0 <= t < ss.len() ==> sent_or_said(#[trigger] ss[t]),
        ys.len() == 0,
        a[u] == b[u] && a[u] is Opened,
    ensures
        false,
{
    assert(b.skip(len)[u - len] == b[u]);
    assert((ys + ss)[u - len] == ss[u - len]);
    assert(sent_or_said(ss[u - len]));
}

/// Where the packets are among the unit's acts `ys`, `at` its datagram.
#[verifier::spinoff_prover]
proof fn lemma_led_places(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, ss: Seq<Act>, len: int, v: int, u: int, at: int, x: Addr)
    requires
        led_blind(h, a, v, u, x),
        b.is_prefix_of(a),
        0 <= len <= u < b.len(),
        b.skip(len) == ys + ss,
        forall|t: int| 0 <= t < ss.len() ==> is_said(#[trigger] ss[t]),
        forall|t: int| 0 <= t < ys.len() ==> (#[trigger] ys[t]) is Tls || dgram_of(ys[t]) == Some(at),
        fed_first_app(ys),
    ensures
        u - len < ys.len(),
        dgram_of(a[v]) == Some(at),
        v <= len,
        forall|t: int| 0 <= t <= u - len ==> (#[trigger] ys[t]) is Opened,
        v == len ==> forall|t: int| 0 < t <= u - len ==> ackless_act(#[trigger] ys[t]),
        forall|t: int| u - len < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
{
    reveal(led_blind);
    assert(b.skip(len).len() == b.len() - len && (ys + ss).len() == ys.len() + ss.len());
    assert forall|t: int| len <= t < b.len() implies #[trigger] b[t] == (ys + ss)[t - len] && b[t] == a[t] by {
        assert(b.skip(len)[t - len] == b[t]);
    }
    assert(!is_rec(a[u]) && a[u] == b[u]);
    assert(u - len < ys.len()) by {
        if u - len >= ys.len() {
            assert(is_said(ss[u - len - ys.len()]));
        }
    }
    assert(b[u] == ys[u - len]);
    assert(dgram_of(a[u]) == Some(at));
    assert(v <= len) by {
        if v > len {
            assert(b[len] == a[len] && b[len] == ys[0]);
            if a[len] is Tls {
                assert(a[v] == b[v] && b[v] == ys[v - len]);
                assert(a[v] is Opened && ys[0] is Tls);
                let k = choose|k: int| len < k < v && (#[trigger] a[k]) is Sent;
                assert(a[k] == b[k]);
                assert(b[k] == ys[k - len]);
                assert(false);
            }
            assert(dgram_of(a[len]) == Some(at));
            assert(false);
        }
    }
    assert forall|t: int| 0 <= t <= u - len implies (#[trigger] ys[t]) is Opened && (v == len && 0 < t ==> ackless_act(ys[t])) by {
        assert(b[len + t] == ys[t] && a[len + t] == b[len + t]);
        assert(!is_rec(a[len + t]));
    }
    assert forall|t: int| u - len < t < ys.len() implies !heard_act(#[trigger] ys[t]) by {
        assert(b[len + t] == ys[t] && a[len + t] == b[len + t]);
    }
}

/// A pump takes no packet with TLS not called (RFC 9001 §5.7), and the unit's acts have no bytes for it.
#[verifier::spinoff_prover]
proof fn lemma_led_pump(old: SpecServer, unit: Unit, new: SpecServer, c: ConnId, at: int, rd: int, len: nat, w: int)
    requires
        unit is Pump,
        pumped(old, unit, new).0 == c,
        unit_ok(old, unit, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        ({
            let ys = log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, at, rd, len);
            &&& 0 <= w < ys.len()
            &&& forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened
            &&& forall|t: int| w < t < ys.len() ==> !heard_act(#[trigger] ys[t])
        }),
    ensures
        false,
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, log) = (s.q.log.len() as int, n.q.log);
    let ys = log_acts(log, e, log.len() as int, at, rd, len);
    match unit {
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, unit, new);
            let (cid, ev, prog) = pumped(old, unit, new);
            crate::heard_step::lemma_pump_rx(s.q, now, rnd, n.q, ev, prog);
            assert(log_ext(s.q.log, log)) by {
                reveal(crate::heard_step::rx_stepped);
                reveal(quictls::api_spec::qs_heard::log_by);
            }
            assert(ys[w] is Opened);
            let k = lemma_log_at(log, e, log.len() as int, at, rd, len, w);
            assert forall|i: int| e <= i < log.len() implies !((#[trigger] log[i]) is Fed) by {
                if log[i] is Fed {
                    lemma_acts_at(log, e, i, at, rd, len, log.len() as int);
                    let t = log_acts(log, e, i, at, rd, len).len() as int;
                    assert(ys[t] is Tls);
                    if t <= w {
                        assert(ys[t] is Opened);
                    } else {
                        assert(heard_act(ys[t]));
                    }
                }
            }
            assert(unfed(s.q.log, log)) by {
                reveal(unfed);
            }
            lemma_pump_fed(s.q, now, rnd, n.q, ev, prog, k);
        },
        _ => {},
    }
}

/// An act of `a` that the history `h` has is at a datagram of it.
proof fn lemma_in_before(h: Seq<Ev>, a: Seq<Act>, v: int)
    requires
        crate::recs::acts_in(h, a),
        0 <= v < a.len(),
        a[v] is Opened,
    ensures
        a[v]->Opened_at < h.len(),
{
    assert(takes(a[v], a[v]->Opened_at));
}

// =====================================================================================================================
// The drop
// =====================================================================================================================

/// The unit that took the datagram, for the lives' own acts `a` at view `i`.
#[verifier::spinoff_prover]
proof fn lemma_led_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int,
    v: int, u: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_blind(h, ts[j].acts.drop_last(), v, u, x),
        led_of(run, units, m).0.ls[j].acts.len() <= u,
    ensures
        ended_first(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(ts[j].acts.drop_last()),
        led_pto(h, cfg, ls[j], whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], ts[j].acts.drop_last()[v]), run[m + 1].slots[c]),
{
    reveal(lift_from);
    lemma_told_run(h, cfg, run, units, ts);
    let a = ts[j].acts.drop_last();
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (n, fs) = (units.len() as int, whole_of(run, units, m));
    assert(a == led_of(run, units, i).0.ls[j].acts && led_of(run, units, i).0.who[c] == j);
    assert(0 <= v < u < a.len() && live_act(a[u])) by {
        reveal(led_blind);
    }
    lemma_ender_begins(h, cfg, run, units, m, i, c, u);
    reveal(ender_life);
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
    lemma_led_unit(h, cfg, ls[j], run[m], units[m], run[m + 1], w, w1, fs, c, j, x, a, v, u);
    assert(w.ls[j].acts.len() > 0 && a[v] == w1.ls[j].acts[v]) by {
        reveal(led_blind);
    }
    lemma_led_say(h, cfg, run, units, ls[j], m, c, j, a, v);
}

/// A unit that observes nothing leaves the time.
proof fn lemma_clock_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !(units[m] is Observe),
    ensures
        run[m + 1].last_now == run[m].last_now,
{
    lemma_unit_of(h, cfg, run, units, m);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
}

/// What `ended_first` says of the unit, given its connection's side.
#[verifier::spinoff_prover]
proof fn lemma_led_say(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int)
    requires
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            &&& w.who.contains_key(c) && w.who[c] == j && w1.who.contains_key(c) && w1.who[c] == j
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.len() > 0
            &&& went_on(h, run[m], units[m], run[m + 1], w, w1)
            &&& w1.ls[j].acts.is_prefix_of(a) && v == w.ls[j].acts.len() && v < w1.ls[j].acts.len()
            &&& forall|t: int| v <= t < w1.ls[j].acts.len() ==> !((#[trigger] w1.ls[j].acts[t]) is Sent)
            &&& first_ended(h, cfg, l, whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], w1.ls[j].acts[v]), run[m].slots[c], run[m
                + 1].slots[c], run[m].last_now)
        }),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        time_of(h, whole_of(run, units, m)[j]) == run[m].last_now,
        !(units[m] is Observe),
    ensures
        ended_first(h, cfg, run, units, l, m, c, j, a[v]),
{
    hide(server_ok_run);
    // the unit that took the first packet past the view was no transmit that ended the life, so its acts are put after the whole ones
    assert(!(led_of(run, units, m + 1).0.ls[j].acts[v] is Sent));
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    lemma_first_goes_on(h, cfg, run, units, m, j, v);
    lemma_clock_stays(h, cfg, run, units, m);
    lemma_first_say(h, cfg, run, units, l, m, c, j, a, v);
}

/// It was kept for three times the PTO that the first packet left.
#[verifier::spinoff_prover]
proof fn lemma_led_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int, b: Seq<Act>,
    g: Seq<Act>, v: int, s: int)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        ended_first(h, cfg, run, units, l, m, c, j, b.drop_last()[v]),
        led_pto(h, cfg, l, whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], b.drop_last()[v]), run[m + 1].slots[c]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(b.drop_last()),
        strip(whole_of(run, units, m)[j]) == strip(led_of(run, units, m).0.ls[j].acts),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        !moved_about(h, ts[j]),
        end_of(run, m, c) <= run[i].last_now,
        b.drop_last()[v] is Opened,
        0 <= s < g.len() - 1 && g[s] is Opened,
        strip(b.drop_last().take(v)) == strip(g.drop_last().take(s)),
    ensures
        lasted_whole(h, cfg, l, g.drop_last(), s + 1),
{
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (a, e, q, f) = (b.drop_last(), g.drop_last(), whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let xs = w1.ls[j].acts.skip(v);
    reveal(ended_first);
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, b, g);
    assert(a.take(v) =~= w.ls[j].acts);
    lemma_first_place(q, xs, e, w.ls[j].acts, s);
    assert(run[m + 1].slots[c].q.h3s.conn.v_pto_spec() == u64::MAX || 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= ended_for(
        h,
        cfg,
        l,
        q.push(moved(q, xs[0])),
        false,
    )) by {
        reveal(first_ended);
    }
    assert(xs[0] == a[v]);
    reveal(led_pto);
    lemma_lasted_for(h, cfg, l, q, xs, e, s, run[m].last_now, run[m + 1].slots[c].q.h3s.conn.v_pto_spec(), run[i].last_now);
}

/// The datagram of the ruling act, in the lives' own acts.
#[verifier::spinoff_prover]
proof fn lemma_led_pair(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    n: int, s: int) -> (r: (int, int))
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        led_last(ls[j].acts.drop_last(), n, s),
    ensures
        ({
            let (v, u) = r;
            let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
            &&& server_ok_run(h, cfg, run, units)
            &&& strip(a) == strip(g) && starts(g)
            &&& a == led_of(run, units, i).0.ls[j].acts
            &&& 0 <= i < units.len() && run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed
            &&& led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
            &&& led_blind(h, a, v, u, x)
            &&& strip(a.take(v)) == strip(g.take(n))
            &&& live_act(a[v])
            &&& g[n] is Opened && 0 < n < g.len()
            &&& 0 <= v < u < a.len() && live_act(a[u]) && !works_on(a, u + 1)
            &&& forall|t: int| u < t < a.len() ==> !heard_act(#[trigger] a[t])
            &&& a[v] is Opened && a[u] is Opened && dgram_of(a[v]) == dgram_of(a[u])
        }),
{
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    assert(server_ok_run(h, cfg, run, units) && strip(a) == strip(g) && starts(g) && a == led_of(run, units, i).0.ls[j].acts && 0 <= i < units.len()
        && run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed && led_of(run, units, i).0.who.contains_key(c)
        && led_of(run, units, i).0.who[c] == j) by {
        reveal(lift_from);
        reveal(run_told);
    }
    let (v, u) = lemma_led_blind(h, a, g, n, s, x);
    assert(g[n] is Opened && 0 < n < g.len()) by {
        reveal(led_last);
    }
    assert(0 <= v < u < a.len() && live_act(a[u]) && !works_on(a, u + 1) && (forall|t: int| u < t < a.len() ==> !heard_act(#[trigger] a[t]))
        && a[v] is Opened && a[u] is Opened && dgram_of(a[v]) == dgram_of(a[u])) by {
        reveal(led_blind);
        assert(!is_rec(a[u]));
    }
    (v, u)
}

/// Why its state went: it was kept that long, or one of `gone_took`'s other grounds.
#[verifier::spinoff_prover]
proof fn lemma_led_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    n: int, s: int) -> (v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        led_last(ls[j].acts.drop_last(), n, s),
    ensures
        lasted_whole(h, cfg, ls[j], ls[j].acts.drop_last(), n + 1) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let (v, u) = lemma_led_pair(h, cfg, run, units, ts, ls, j, x, i, c, n, s);
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
    }
    assert(dgram_of(a[0]) != dgram_of(a[u]) && dgram_of(a[0]) is Some) by {
        reveal(led_blind);
    }
    lemma_led_born(h, cfg, run, units, m, i, c, v, u);
    if u < led_of(run, units, m).0.ls[j].acts.len() {
        lemma_kept_else(h, cfg, run, units, ts, ls, j, x, i, c, m, u);
    } else {
        lemma_led_ending(h, cfg, run, units, ts, ls, j, x, i, c, m, v, u, n);
    }
    v
}

/// ... and the period was over when its state went.
#[verifier::spinoff_prover]
proof fn lemma_led_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int,
    v: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        ended_first(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]),
        led_pto(h, cfg, ls[j], whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], ts[j].acts.drop_last()[v]), run[m + 1].slots[c]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(ts[j].acts.drop_last()),
        end_of(run, m, c) <= run[i].last_now,
        0 <= v < ts[j].acts.drop_last().len() && ts[j].acts.drop_last()[v] is Opened && live_act(ts[j].acts.drop_last()[v]),
        0 < n < ls[j].acts.drop_last().len() && ls[j].acts.drop_last()[n] is Opened,
        strip(ts[j].acts.drop_last().take(v)) == strip(ls[j].acts.drop_last().take(n)),
    ensures
        lasted_whole(h, cfg, ls[j], ls[j].acts.drop_last(), n + 1),
{
    reveal(lift_from);
    lemma_told_run(h, cfg, run, units, ts);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    lemma_led_lasts(h, cfg, run, units, ts, ls[j], m, i, c, j, ts[j].acts, ls[j].acts, v, n);
}

/// ... of a connection that the unit which took the datagram ended.
#[verifier::spinoff_prover]
proof fn lemma_led_ending(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int,
    v: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_blind(h, ts[j].acts.drop_last(), v, u, x),
        led_of(run, units, m).0.ls[j].acts.len() <= u,
        0 <= v < ts[j].acts.drop_last().len() && ts[j].acts.drop_last()[v] is Opened && live_act(ts[j].acts.drop_last()[v]),
        0 < n < ls[j].acts.drop_last().len() && ls[j].acts.drop_last()[n] is Opened,
        strip(ts[j].acts.drop_last().take(v)) == strip(ls[j].acts.drop_last().take(n)),
    ensures
        lasted_whole(h, cfg, ls[j], ls[j].acts.drop_last(), n + 1) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_led_run(h, cfg, run, units, ts, ls, j, x, i, c, m, v, u);
    lemma_unstranded(h, cfg, run, units, ts, ls, j, x, i, c, m);
    lemma_took_why(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    if end_of(run, m, c) <= run[i].last_now {
        lemma_led_took(h, cfg, run, units, ts, ls, j, x, i, c, m, v, n);
    } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        lemma_took_timed(h, cfg, run, units, ts, ls, j, x, i, c, k);
    }
}

/// A connection ended by a packet that was not its datagram's first is kept as long as it has to be (`gone_ok`).
#[verifier::spinoff_prover]
pub proof fn lemma_gone_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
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
        clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_led(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let (l, g, at) = (ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at);
    let (n, s) = choose|n: int, s: int| #[trigger] led_close_at(h, cfg, l, g, at, n, s);
    let (i, c) = lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    assert(at == run[i].hist.len() as int) by {
        reveal(lift_from);
    }
    lemma_led_why(h, cfg, run, units, ts, ls, j, x, i, c, n, s);
    lemma_led_cases(h, cfg, l, n, s, x);
}

/// ... given why.
#[verifier::spinoff_prover]
proof fn lemma_led_cases(h: Seq<Ev>, cfg: SpecConfig, m: Life, n: int, s: int, x: Addr)
    requires
        one_clock(h),
        clocked(h, m),
        one_address(h, m, x),
        m.acts.len() > 0 && m.acts.last() is Gone,
        led_close_at(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at, n, s),
        lasted_whole(h, cfg, m, m.acts.drop_last(), n + 1) || kept_or_why(h, cfg, m, m.acts.drop_last()),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    reveal(led_last);
    let (a, at) = (m.acts.drop_last(), m.acts.last()->Gone_at);
    assert(ending(h, cfg, m, a.take(s + 1)));
    assert forall|i: int| 0 <= i < s + 1 implies !ending(h, cfg, m, #[trigger] a.take(i)) by {
        assert(!ending(h, cfg, m, a.take(i + 0)));
    }
    assert(a[s] is Opened);
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    assert(live_act(a[s]));
    assert forall|k: int| 0 <= k <= a.len() && !#[trigger] works_on(a, k) implies s < k by {
        if k <= s {
            assert(works_on(a, k));
        }
    }
    lemma_before(h, m, x);
    if lasted_whole(h, cfg, m, a, n + 1) {
        assert(led_last_to(a, n, s)) by {
            assert forall|i: int| n < i <= s implies (#[trigger] a[i]) is Opened && ackless_act(a[i]) by {}
        }
        lemma_led_same(h, cfg, m, a, n, s, x);
        lemma_by_lasted_at(h, cfg, m, a, s, s + 1);
    } else if exists|k: int| #[trigger] waited_at(h, cfg, m, a, k) {
        let k = choose|k: int| #[trigger] waited_at(h, cfg, m, a, k);
        assert(0 <= k <= a.len() && !works_on(a, k));
        lemma_by_waited(h, cfg, m, s, k, x);
    } else {
        let k = choose|k: int| #[trigger] lasted_at(h, cfg, m, a, k);
        assert(0 <= k <= a.len() && !works_on(a, k));
        lemma_no_later(h, m, s + 1, k);
        lemma_same_kept(h, cfg, m, a, s + 1, k, x);
        lemma_by_lasted_at(h, cfg, m, a, s, k);
    }
}

/// Act `s` of `a` and those back to act `n` are packets, those after `n` with no ACK frame.
pub open spec fn led_last_to(a: Seq<Act>, n: int, s: int) -> bool {
    &&& 0 < n <= s < a.len()
    &&& forall|i: int| n < i <= s ==> (#[trigger] a[i]) is Opened && ackless_act(a[i])
}

#[verifier::spinoff_prover]
proof fn lemma_led_same(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, n: int, s: int, x: Addr)
    requires
        homebody(h, a, x),
        a[0] is Opened || a[0] is Refused,
        led_last_to(a, n, s),
    ensures
        kept_for(h, cfg, m, a.take(s + 1), false) == kept_for(h, cfg, m, a.take(n + 1), false),
        time_of(h, a.take(s + 1)) == time_of(h, a.take(n + 1)),
    decreases s - n,
{
    hide(kept_for);
    // the later packets leave the round trip and the clock as the first left them (RFC 9002 §5)
    if s > n {
        let b = a.take(s);
        assert(a.take(s + 1) =~= b.push(a[s]));
        assert(a[s] is Opened && ackless_act(a[s]));
        assert(homebody(h, b.push(a[s]), x) && homebody(h, b, x)) by {
            lemma_home_take(h, b.push(a[s]), a, x);
            lemma_home_take(h, b, a, x);
        }
        assert(b[0] == a[0] && b.len() > 0);
        lemma_led_step(h, cfg, m, b, a[s], x);
        lemma_led_same(h, cfg, m, a, n, s - 1, x);
    }
}

/// Such a packet after the acts `b` leaves how long the connection is kept, and the clock.
#[verifier::spinoff_prover]
proof fn lemma_led_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, y: Act, x: Addr)
    requires
        b.len() > 0 && (b[0] is Opened || b[0] is Refused),
        ackless_act(y),
        homebody(h, b, x),
        homebody(h, b.push(y), x),
    ensures
        kept_for(h, cfg, l, b.push(y), false) == kept_for(h, cfg, l, b, false),
        time_of(h, b.push(y)) == time_of(h, b),
{
    let f = b.push(y);
    crate::home::lemma_home_push(h, b, y, x);
    lemma_quiet_rtt(h, cfg, l, b, y, y->Opened_p.frames.len() as int, x);
    assert(rtt(h, cfg, l, f, x) == rtt(h, cfg, l, b, x)) by {
        assert(f.drop_last() =~= b && f.last() == y);
    }
    lemma_opened_keeps(h, cfg, l, b, y);
    assert(f[0] == b[0]);
    lemma_home_path(h, cfg, l, b, x);
    lemma_home_path(h, cfg, l, f, x);
    lemma_three(h, cfg, l, f, x);
    lemma_three(h, cfg, l, b, x);
}

/// A packet leaves the clock and what TLS was given.
proof fn lemma_opened_keeps(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, y: Act)
    requires
        y is Opened,
        b.len() > 0,
    ensures
        tls(h, cfg, l, b.push(y)) == tls(h, cfg, l, b),
        time_of(h, b.push(y)) == time_of(h, b),
{
    assert(b.push(y).drop_last() =~= b && b.push(y).last() == y);
}

/// The packets among the acts of a unit that made a connection are of one datagram, the first act's.
proof fn lemma_led_one_dgram(a: Seq<Act>, log: Seq<TlsCall>, at: int, r: int, ss: Seq<Act>, u: int)
    requires
        ({
            let b = log_acts(log, 1, log.len() as int, at, r, 0) + ss;
            0 <= u < b.len() && b.is_prefix_of(a)
        }),
        a[u] is Opened,
        dgram_of(a[0]) is Some,
        forall|t: int| 0 <= t < ss.len() ==> is_said(#[trigger] ss[t]),
    ensures
        dgram_of(a[0]) == dgram_of(a[u]),
{
    let ys = log_acts(log, 1, log.len() as int, at, r, 0);
    lemma_log_dgram(log, 1, log.len() as int, at, r, 0);
    let b = ys + ss;
    assert(a.take(b.len() as int)[u] == b[u] && a.take(b.len() as int)[0] == b[0]);
    assert(u < ys.len()) by {
        if u >= ys.len() {
            assert(is_said(ss[u - ys.len()]));
        }
    }
    assert(b[u] == ys[u] && b[0] == ys[0]);
}

/// Born and ended by one datagram, its last packet is of the datagram of the first act: the first packet of `led_last` is not.
proof fn lemma_led_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int, u: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            &&& 0 < v < u < a.len() && a[u] is Opened
            &&& dgram_of(a[0]) != dgram_of(a[u]) && dgram_of(a[0]) is Some
        }),
    ensures
        run[m].slots.contains_key(c),
{
    hide(server_ok_run);
    if !run[m].slots.contains_key(c) {
        let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
        let ss = lemma_born_shut(h, cfg, run, units, m, i, c, u);
        let log = run[m + 1].slots[c].q.log;
        lemma_led_one_dgram(a, log, run[m].hist.len() as int, draw_ix(run[m].hist), ss, u);
    }
}

} // verus!
