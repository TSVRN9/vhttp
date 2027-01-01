//! A connection ended by a packet that was not the first of its datagram (RFC 9000 §12.2, `closed_led`): as an ACK packet and a
//! CONNECTION_CLOSE in one datagram. Of the datagram's packets, the closing one too, any may have ACK frames, but no two of one packet
//! number space (`gone_spaced`). The call did all the frames of the packets before and, of the closing one, those before the one that ended
//! it (quictls `lemma_lead_last`); so the closing or draining period has a round trip that those packets and frames give (RFC 9000 §10.2,
//! RFC 9002 §5), and the state that went was kept that long (`lemma_gone_led`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::critic::ended::lemma_upto_bounds;
use crate::exact::*;
use crate::fated::tp_is;
use crate::gone::*;
use crate::gone_closed::*;
use crate::gone_first::*;
use crate::gone_idle::{clocked, lemma_still};
use crate::gone_kept::*;
use crate::gone_kept::heard_at;
use crate::gone_lift::*;
use crate::gone_told::*;
use crate::decided::{agrees, all_judged};
use crate::gone_took::{lemma_idle_rtt, lemma_kept_by, lemma_left, lemma_left_from, lemma_left_rtt};
use crate::gone_waited::lemma_three;
use crate::h3_told::is_said;
use crate::heard::*;
use crate::heard_step::act_of;
use crate::home::*;
use crate::home_ack::{lemma_quiet_rtt, lemma_top_cat, lemma_top_frs, one_addr, stands};
use crate::recs::{flights, tied};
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
use quic::api_spec::ld_after::{lemma_frames_grew, lemma_idle_grew};
use quic::api_spec::ld_gone::given_up;
use quic::api_spec::ld_path::{homed, no_answer};
use quic::api_spec::ld_run::{clamped, ld_ok, sents, LdRun};
use quic::api::recovery::{sp, AckTp};
use crate::gone_pn::numbers_out;
use crate::woven::lemma_wholes_upto;
use quictls::qsg::went::lone;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_acts::acts_ok;
use quictls::api_spec::qs_ran::{ack_tp_in, none_got};
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::tls_fold;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::api_spec::tls_broke::unfed;
#[cfg(verus_keep_ghost)]
use crate::gone_first::{fed_first_app, lemma_led_order};
use quictls::ends::*;
use quictls::glue::TlsCall;
use quictls::qsg::heard_lead::lemma_lead_kept;
use quic::api_spec::ld_path::unreset;
use crate::home_ack::apart_all;
use crate::late::given_too;
use quictls::qsg::heard_one::{lemma_pump_fed, one_got};
use crate::gone_fed::{came_between, fed_kept, lemma_before_fed};

verus! {

// =====================================================================================================================
// The shape
// =====================================================================================================================

/// The packet of act `x` has no ACK frame.
pub open spec fn ackless_act(x: Act) -> bool {
    x matches Act::Opened { p, .. } && forall|i: int| 0 <= i < p.frames.len() ==> !((#[trigger] p.frames[i]) is Ack)
}

/// Act `s` of `a` is the last packet taken, and act `n` before it the first of its datagram; all between are that datagram's
/// packets, whatever ACK frames they have; and the first is no 1-RTT packet right after bytes for TLS (`fed_kept`).
#[verifier::opaque]
pub open spec fn led_last(h: Seq<Ev>, a: Seq<Act>, n: int, s: int) -> bool {
    &&& 0 < n < s < a.len() && !works_on(a, s + 1)
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
    &&& forall|i: int| 0 <= i < n && dgram_of(#[trigger] a[i]) is Some ==> dgram_of(a[i]) != dgram_of(a[n])
    &&& forall|i: int| n <= i <= s ==> (#[trigger] a[i]) is Opened && dgram_of(a[i]) == dgram_of(a[n])
    &&& !fed_kept(h, a, n)
}

/// The connection was ended by such a packet (`closed_by_packet` of one that is not its datagram's first).
pub open spec fn closed_led(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|n: int, s: int| #[trigger] led_close_at(h, cfg, l, a, at, n, s)
}

/// ... acts `n` to `s` of `a` are those packets.
pub open spec fn led_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, n: int, s: int) -> bool {
    &&& led_last(h, a, n, s) && ending(h, cfg, l, a.take(s + 1))
    &&& !asked_ever(h, a)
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
    &&& !fed_kept(h, a, v)
    &&& forall|t: int| v <= t <= u && !is_rec(#[trigger] a[t]) ==> a[t] is Opened && dgram_of(a[t]) == dgram_of(a[v])
}

/// One act of `g` before `n` in `a`'s terms.
pub(crate) proof fn lemma_back(a: Seq<Act>, g: Seq<Act>, v: int, n: int, t: int) -> (k: int)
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
        led_last(h, g, n, s),
    ensures
        led_blind(h, a, r.0, r.1, x),
        0 <= r.0 < a.len() && a[r.0] is Opened,
        strip(a.take(r.0)) == strip(g.take(n)),
        blank(a[r.0]) == blank(g[n]),
        0 <= r.1 < a.len() && strip(a.take(r.1)) == strip(g.take(s)),
        blank(a[r.1]) == blank(g[s]),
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
    assert(blank(a[v]) == blank(g[n]));
    assert(!fed_kept(h, a, v));
    assert forall|t: int| v <= t <= u && !is_rec(#[trigger] a[t]) implies a[t] is Opened && dgram_of(a[t]) == dgram_of(a[v]) by {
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
pub(crate) proof fn lemma_back_same(g: Seq<Act>, k: int, n: int, a: Seq<Act>, t: int)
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

/// The entry of the closing packet, `w` of the log's acts, and what the others are.
#[verifier::spinoff_prover]
proof fn lemma_log_led(log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, w: int) -> (kc: int)
    requires
        0 <= n <= log.len(),
        ({
            let ys = log_acts(log, n, log.len() as int, at, r, m);
            &&& 0 <= w < ys.len()
            &&& forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened
            &&& forall|t: int| w < t < ys.len() ==> !heard_act(#[trigger] ys[t])
        }),
    ensures
        n <= kc < log.len(),
        log[kc] is Got,
        forall|v: int| kc < v < log.len() ==> !((#[trigger] log[v]) is Got),
        forall|v: int| n <= v < log.len() ==> !((#[trigger] log[v]) is Fed),
        log_acts(log, n, kc, at, r, m).len() == w,
        log_acts(log, n, log.len() as int, at, r, m)[w]->Opened_p == log[kc]->Got_p,
{
    let len = log.len() as int;
    let ys = log_acts(log, n, len, at, r, m);
    let kc = lemma_log_at(log, n, len, at, r, m, w);
    assert forall|v: int| kc < v < len implies !((#[trigger] log[v]) is Got) by {
        if log[v] is Got {
            lemma_acts_at(log, n, v, at, r, m, len);
            lemma_acts_at(log, n, kc, at, r, m, v);
            let t = log_acts(log, n, v, at, r, m).len() as int;
            assert(ys[t] == act_of(log[v], at, r, seen_acts(log, n, log[v], m)));
            assert(heard_act(ys[t]));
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
    kc
}

/// TLS is as it was while it is given nothing.
proof fn lemma_fold_unfed(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int, k: int)
    requires
        0 <= n <= k <= log.len(),
        forall|v: int| n <= v < k ==> !((#[trigger] log[v]) is Fed),
    ensures
        tls_fold(cfg, tp, log.take(k)) == tls_fold(cfg, tp, log.take(n)),
    decreases k - n,
{
    if k > n {
        lemma_fold_unfed(cfg, tp, log, n, k - 1);
        let b = log.take(k);
        assert(b.drop_last() =~= log.take(k - 1) && b.last() == log[k - 1]);
        reveal_with_fuel(tls_fold, 1);
    }
}

// =====================================================================================================================
// Packets taken one after another
// =====================================================================================================================

// =====================================================================================================================
// The call
// =====================================================================================================================

/// What the call left: `y` is the closing packet, after the acts `q`.
#[verifier::opaque]
pub open spec fn led_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot) -> bool {
    let p = n.q.h3s.conn.v_pto_spec();
    p == u64::MAX || 3 * p >= ended_for(h, cfg, l, q.push(y), false)
}

/// The period that the call began is no shorter than what the closing packet `y` asks, after the acts `q`, when the first `f` of its frames
/// left the estimate that they give.
#[verifier::spinoff_prover]
proof fn lemma_led_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, f: int, s: SpecSlot, n: SpecSlot, r1: LdRun, x: Addr)
    requires
        y is Opened,
        home_act(h, y, x),
        homebody(h, q, x),
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
        0 <= f <= y->Opened_p.frames.len(),
        r1.now_state().v.rtt[0] == rtt_acked(h, cfg, l, q, cut_to(y, f), f, x),
        ld_idle(r1, n.q.h3s.conn.ld),
        ld_ok(n.q.h3s.conn.ld) && homed(n.q.h3s.conn.ld, 0),
        n.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1),
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        led_pto(h, cfg, l, q, y, n),
{
    let r = n.q.h3s.conn.ld;
    let (i, j) = (r1.steps.len() as int, r.steps.len() as int);
    assert(r1.now_state() == r.at(i) && 0 <= i <= j && forall|v: int| i <= v < j ==> no_frames((#[trigger] r.steps[v]).act)) by {
        reveal(ld_idle);
        lemma_prefix_run(r1, r);
    }
    lemma_idle_rtt(r, i, j);
    assert(r.at(j) == r.now_state());
    lemma_pto_tail(n);
    lemma_kept_by(h, cfg, l, q, y, f, x);
    let a = q.push(y);
    assert(a.last() == y);
    lemma_upto_bounds(h, cfg, l, a, f, y->Opened_p.frames.len());
    reveal(led_pto);
}

/// A history that another goes on from by no frame is well formed with it.
pub(crate) proof fn lemma_prefix_run(z: LdRun, r: LdRun)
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

/// The slot that the datagram ended, `s` before the call and `n` after, `q` the life's acts before it: what the call's log says of the
/// client's parameters, and its timer.
#[verifier::spinoff_prover]
proof fn lemma_led_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, n: SpecSlot, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, x: Addr, kc: int)
    requires
        exists|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev),
        from == x,
        s.q.h3s.conn.v_phase_spec() is Open,
        !(n.q.h3s.conn.v_phase_spec() is Open),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.rs is Some,
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        s.q.log.len() <= kc < n.q.log.len() && n.q.log[kc] is Got,
        forall|v: int| s.q.log.len() <= v < n.q.log.len() ==> !((#[trigger] n.q.log[v]) is Fed),
    ensures
        one_addr(s.addrs, 0, x),
        lone(s.q, 0),
        ended_in(s.q.h3s.conn, n.q.h3s.conn, now, false),
        tls_fold(cfg.chains, l.tp, n.q.log.take(kc)) == tls(h, cfg, l, q),
        tp_is(h, cfg, l, q, ack_tp_in(n.q.log.take(kc).take(n.q.log[kc]->Got_seen as int))),
        n.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1),
        quic::conn::conn_ld_ok(n.q.h3s.conn),
{
    hide(tls::server::spec_on_crypto);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
    assert(one_addr(s.addrs, 0, x) && s.addrs.contains_key(0)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    assert(path == 0);
    lemma_slot_lone(h, cfg, l, q, s, now, x);
    lemma_first_ends(s.q, n.q, d, 0, rnd, ev, now);
    lemma_slot_log(h, cfg, l, q, s.q, n.q, d, rnd, ev, now, kc);
    let (n0, log) = (s.q.log.len() as int, n.q.log);
    assert(log.take(kc).take(log[kc]->Got_seen as int) =~= log.take(log[kc]->Got_seen as int));
    assert(log.take(n0) =~= s.q.log) by {
        reveal(log_ext);
    }
    lemma_fold_unfed(cfg.chains, l.tp, log, n0, kc);
    assert(unfed(s.q.log, log)) by {
        reveal(unfed);
    }
    lemma_lead_kept(s.q, d, 0, now, rnd, n.q, ev);
    assert(n.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1)) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(s.q.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(n.q.h3s.conn);
        reveal(counts_seen);
        reveal(home_slot);
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
}

/// The closing packet `y`'s first `f` frames, after the whole life's acts `q`: the period that the call began is no shorter than it asks.
#[verifier::spinoff_prover]
proof fn lemma_led_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, f: int, r0: LdRun, r1: LdRun, s: SpecSlot, n: SpecSlot, x: Addr, now: u64, tp: AckTp)
    requires
        y is Opened,
        home_act(h, y, x),
        0 <= f <= y->Opened_p.frames.len(),
        ld_frames(r0, r1, of_kind(y->Opened_p.kind, y->Opened_p.frames.take(f)), now, tp),
        ld_idle(r1, n.q.h3s.conn.ld),
        ld_ok(n.q.h3s.conn.ld) && homed(n.q.h3s.conn.ld, 0),
        stands(h, q, r0, r0.steps.len() as int, n.addrs, 0, x),
        ld_ok(r0) && unreset(r0) && homebody(h, q, x),
        slot_addr(n.addrs, 0) == x,
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
        sync(h, cfg, l, q, r0.now_state(), 0, x),
        tp_is(h, cfg, l, q, tp),
        r0.now_state().clock <= now,
        time_of(h, q) == now,
        n.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1),
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        led_pto(h, cfg, l, q, y, n),
{
    let r = n.q.h3s.conn.ld;
    assert(ld_ok(r1) && homed(r1, 0)) by {
        reveal(ld_idle);
        lemma_prefix_run(r1, r);
    }
    lemma_left_from(h, cfg, l, q, y, f, r0, r1, n.addrs, x, now, tp);
    lemma_left_rtt(h, cfg, l, q, cut_to(y, f), r0, r1, x);
    assert(cut_to(y, f)->Opened_p.frames.len() == f);
    lemma_led_period(h, cfg, l, q, y, f, s, n, r1, x);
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
        old.hist.len() > 0 && old.hist[0] is Start,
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
        forall|t: int| u - w.ls[j].acts.len() < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        ys.take(u - w.ls[j].acts.len()) == w2.ls[j].acts.subrange(w.ls[j].acts.len() as int, u),
        ys[u - w.ls[j].acts.len()] == w2.ls[j].acts[u],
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
    crate::gone_first::lemma_unit_fresh(h, old, unit, new, w, w2, c);
    crate::gone_first::lemma_log_turn(log, e, log.len() as int, at, rd, len as nat);
    assert forall|i: int, k: int| 0 <= i < k < ys.len() && (#[trigger] ys[i]) is Tls && (#[trigger] ys[k]) is Opened implies !came_between(h, ys[i]->Tls_rand,
        ys[k]->Opened_at) by {
        assert(ys[i]->Tls_rand == rd);
        assert(dgram_of(ys[k]) == Some(at));
    }
    lemma_led_acts(h, a, b, ys, ss, len, v, u, at, x);
    lemma_shape_tail(b, ys, ss, len, u);
    ys
}

/// ... whose acts after the life's first `len` begin with `ys`.
proof fn lemma_shape_tail(b: Seq<Act>, ys: Seq<Act>, ss: Seq<Act>, len: int, u: int)
    requires
        0 <= len <= u < b.len(),
        u - len < ys.len(),
        b.skip(len) == ys + ss,
    ensures
        ys.take(u - len) == b.subrange(len, u),
        ys[u - len] == b[u],
        ys[0] == b[len],
{
    assert(b.skip(len).len() == b.len() - len && (ys + ss).len() == ys.len() + ss.len());
    assert forall|t: int| 0 <= t <= u - len implies #[trigger] ys[t] == b[len + t] by {
        assert(b.skip(len)[t] == b[len + t] && (ys + ss)[t] == ys[t]);
    }
    assert(ys[0] == b[len + 0]);
    assert(ys.take(u - len) =~= b.subrange(len, u));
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
        // the unit's calls of TLS were of the turn that took up its packets' datagram
        forall|i: int, k: int|
            0 <= i < k < ys.len() && (#[trigger] ys[i]) is Tls && (#[trigger] ys[k]) is Opened ==> !came_between(h, ys[i]->Tls_rand, ys[k]->Opened_at),
    ensures
        0 <= u - len < ys.len(),
        dgram_of(a[v]) == Some(at),
        v <= len && v < u,
        forall|t: int| len <= t < b.len() ==> !((#[trigger] b[t]) is Sent),
        forall|t: int| 0 <= t <= u - len ==> (#[trigger] ys[t]) is Opened,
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

/// What the datagram's call asks of the server before the unit.
#[verifier::spinoff_prover]
proof fn lemma_dgram_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, unit: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId,
    j: int, x: Addr)
    requires
        unit is Datagram,
        hears(old, unit, new, c),
        went_on(h, old, unit, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        l.tp == w.ls[j].tp,
        counts_seen(h, cfg, l, fs[j], old.slots[c], old.last_now, x),
        homebody(h, w2.ls[j].acts, x),
        stayed(h, w2, j, x),
        w.ls[j].acts.len() < w2.ls[j].acts.len(),
    ensures
        ({
            let s = old.slots[c];
            &&& delivered(old, c, unit->Datagram_d, unit->Datagram_from, unit->Datagram_now, unit->Datagram_rnd, new)
            &&& unit->Datagram_from == x
            &&& unit->Datagram_now == old.last_now
            &&& s.q.log.len() <= new.slots[c].q.log.len()
            &&& s.q.h3s.conn.now <= old.last_now && s.q.h3s.conn.ld.now_state().clock <= old.last_now
            &&& s.q.h3s.conn.rs is Some
            &&& s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp
            &&& tls(h, cfg, l, fs[j]) == tls_fold(cfg.chains, l.tp, s.q.log)
            &&& all_judged(h, fs[j])
        }),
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
            lemma_judged_life(h, old, w, fs, j);
            lemma_home_skip(h, b, len, x);
            assert(w.ls[j].acts.is_prefix_of(b) && b.take(len) =~= w.ls[j].acts) by {
                lemma_unit_parts(h, old, unit, new, w, w2, c, j);
            }
            lemma_went_stayed(h, old, unit, new, w, w2, j, x);
            lemma_before_unit(h, cfg, l, old, w, fs, c, x);
        },
        _ => {},
    }
}

/// The acts of life `j` before a unit judged each packet that they decided.
proof fn lemma_judged_life(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, j: int)
    requires
        crate::judged_run::judged_at(h, s, w, fs),
        wholes(w.ls, fs),
        0 <= j < w.ls.len(),
    ensures
        all_judged(h, fs[j]),
{
    reveal(crate::judged_run::judged_at);
    reveal(wholes);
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
        // the unit's calls of TLS were of the turn that took up its packets' datagram
        forall|i: int, k: int|
            0 <= i < k < ys.len() && (#[trigger] ys[i]) is Tls && (#[trigger] ys[k]) is Opened ==> !came_between(h, ys[i]->Tls_rand, ys[k]->Opened_at),
    ensures
        u - len < ys.len(),
        dgram_of(a[v]) == Some(at),
        v <= len,
        forall|t: int| 0 <= t <= u - len ==> (#[trigger] ys[t]) is Opened,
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
            assert(b[v - 1] == ys[v - 1 - len] && b[v - 1] == a[v - 1]);
            assert(b[v] == ys[v - len] && b[v] == a[v]);
            if a[v - 1] is Tls {
                lemma_before_fed(a, v);
                assert(a.take(v).drop_last() =~= a.take(v - 1) && a.take(v).last() == a[v - 1]);
                assert(strip(a.take(v)).last() == a[v - 1]);
                assert(ys[v - 1 - len] is Tls);
                assert(ys[v - len] is Opened);
                assert(a[v]->Opened_p.kind is OneRtt);
            }
            assert(dgram_of(a[v - 1]) == Some(at));
            assert(false);
        }
    }
    assert forall|t: int| 0 <= t <= u - len implies (#[trigger] ys[t]) is Opened by {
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
        ended_by(run, units, m, c),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(ts[j].acts.drop_last()),
        led_left(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last(), v, u),
{
    hide(server_ok_run);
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
    lemma_led_done(h, cfg, run, units, ls, m, c, j, a, v, u, x);
}

/// The unit was the datagram of those packets, which the life's own acts `ys` begin with; and the closing packet's entry of the log.
#[verifier::spinoff_prover]
proof fn lemma_led_entry(h: Seq<Ev>, old: SpecServer, unit: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, x: Addr, a: Seq<Act>, v: int, u: int) -> (kc: int)
    requires
        went_on(h, old, unit, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        old.hist.len() > 0 && old.hist[0] is Start,
        homebody(h, w2.ls[j].acts, x),
        w2.ls[j].acts.is_prefix_of(a),
        led_blind(h, a, v, u, x),
        w.ls[j].acts.len() <= u,
        u < w2.ls[j].acts.len(),
    ensures
        unit is Datagram,
        hears(old, unit, new, c),
        v == w.ls[j].acts.len(),
        ({
            let (n0, log, xs) = (old.slots[c].q.log.len() as int, new.slots[c].q.log, w2.ls[j].acts.skip(v));
            let n = log_acts(log, n0, kc, old.hist.len() as int, draw_ix(old.hist), w.ls[j].acts.len()).len() as int;
            &&& n0 <= kc < log.len() && log[kc] is Got && none_got(log, kc + 1)
            &&& forall|t: int| n0 <= t < log.len() ==> !((#[trigger] log[t]) is Fed)
            &&& n == u - v && n < xs.len() && xs[n] == a[u] && xs.take(n) == a.subrange(v, u)
            &&& a[u] is Opened && a[u]->Opened_p == log[kc]->Got_p && home_act(h, a[u], x)
            &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
        }),
{
    let ys = lemma_led_shape(h, old, unit, new, w, w2, c, j, x, a, v, u);
    let (len, at, rd, b) = (w.ls[j].acts.len() as int, heard_at(old, unit, w, c), draw_ix(old.hist), w2.ls[j].acts);
    match unit {
        Unit::Datagram { .. } => {},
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
    assert(a[u] == b[u] && ys[u - len] == b[u]);
    assert(b.skip(v).take(u - v) =~= a.subrange(v, u)) by {
        assert(a.take(b.len() as int) == b);
    }
    assert forall|t: int| 0 <= t < b.skip(v).len() implies !((#[trigger] b.skip(v)[t]) is Sent) by {
        assert(b.skip(v)[t] == b[v + t]);
    }
    lemma_log_led(new.slots[c].q.log, old.slots[c].q.log.len() as int, at, rd, len as nat, u - len)
}

/// That entry `kc` of the log, and what the slots before and after the datagram say of it.
#[verifier::spinoff_prover]
proof fn lemma_led_kc(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, a: Seq<Act>, v: int, u: int, x: Addr)
    -> (kc: int)
    requires
        ({
            let (w, w1, fs) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, whole_of(run, units, m));
            &&& went_on(h, run[m], units[m], run[m + 1], w, w1)
            &&& seen_at(h, cfg, run[m], w, fs)
            &&& w.who.contains_key(c) && w1.who.contains_key(c) && w1.who[c] == w.who[c] && w.who[c] == j
            &&& 0 <= j < w.ls.len()
            &&& run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c)
            &&& run[m].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
            &&& ls[j].tp == w.ls[j].tp && tps_as(w1, ls)
            &&& counts_seen(h, cfg, ls[j], fs[j], run[m].slots[c], run[m].last_now, x)
            &&& homebody(h, w1.ls[j].acts, x)
            &&& stayed(h, w1, j, x)
            &&& w1.ls[j].acts.is_prefix_of(a)
            &&& led_blind(h, a, v, u, x)
            &&& w.ls[j].acts.len() <= u && u < w1.ls[j].acts.len()
            &&& crate::slot_paths::slot_on_paths(run[m + 1].slots[c])
            &&& run[m + 1].slots[c].addrs.contains_key(0)
            &&& time_of(h, fs[j]) == run[m].last_now && homebody(h, fs[j], x)
        }),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].hist.len() > 0 && run[m].hist[0] is Start,
    ensures
        ({
            let (w, w1, fs) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, whole_of(run, units, m));
            let (old, unit, new, l) = (run[m], units[m], run[m + 1], ls[j]);
            let (s, n) = (old.slots[c], new.slots[c]);
            let (n0, log, xs) = (s.q.log.len() as int, n.q.log, w1.ls[j].acts.skip(v));
            let k = log_acts(log, n0, kc, old.hist.len() as int, draw_ix(old.hist), w.ls[j].acts.len()).len() as int;
            let (d, from, now, rnd) = (unit->Datagram_d, unit->Datagram_from, unit->Datagram_now, unit->Datagram_rnd);
            &&& unit is Datagram && hears(old, unit, new, c)
            &&& w.ls[j].acts.len() == v
            &&& n0 <= kc < log.len() && log[kc] is Got && none_got(log, kc + 1)
            &&& k == u - v && k < xs.len() && xs[k] == a[u] && xs.take(k) == a.subrange(v, u)
            &&& a[u] is Opened && a[u]->Opened_p == log[kc]->Got_p && home_act(h, a[u], x)
            &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
            &&& j < w1.ls.len() && leader(w1, j) == c
            &&& crate::ending_heard::cuts_here(old, unit, new, w1, j)
            &&& shell_route(old, d, from) == quic::route::SpecRoute::Existing(c)
            &&& delivered(old, c, d, from, now, rnd, new)
            &&& now == old.last_now
            &&& ended_in(s.q.h3s.conn, n.q.h3s.conn, now, false)
            &&& tls_fold(cfg.chains, l.tp, log.take(kc)) == tls(h, cfg, l, fs[j])
            &&& tp_is(h, cfg, l, fs[j], ack_tp_in(log.take(kc).take(log[kc]->Got_seen as int)))
            &&& n.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, fs[j]).1)
            &&& quic::conn::conn_ld_ok(n.q.h3s.conn)
        }),
{
    hide(server_ok_run);
    let (w, w1, fs) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, whole_of(run, units, m));
    let (old, unit, new, l) = (run[m], units[m], run[m + 1], ls[j]);
    let (s, n) = (old.slots[c], new.slots[c]);
    let kc = lemma_led_entry(h, old, unit, new, w, w1, c, j, x, a, v, u);
    let (d, from, now, rnd) = (unit->Datagram_d, unit->Datagram_from, unit->Datagram_now, unit->Datagram_rnd);
    lemma_dgram_before(h, cfg, l, old, unit, new, w, w1, fs, c, j, x);
    lemma_led_slot(h, cfg, l, fs[j], s, n, d, from, now, rnd, x, kc);
    assert(j < w1.ls.len() && led(w1, j) && leader(w1, j) == c) by {
        lemma_went_worlds(h, old, unit, new, w, w1);
        lemma_went_grows(h, old, unit, new, w, w1);
    }
    crate::ending_heard::lemma_cut_there(old, c, d, from, now, rnd, new);
    assert(shell_route(old, d, from) == quic::route::SpecRoute::Existing(c)) by {
        reveal(hears);
    }
    kc
}

/// What `cut_left::lemma_closing_left` leaves of a call that took the closing packet `y`: after the acts `q`, recovery at `r0`, and at `r1`
/// once the packet's first `f` frames are in, no shorter than the call's own `n`.
#[verifier::opaque]
spec fn left_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, f: int, r0: LdRun, r1: LdRun, n: SpecSlot, x: Addr, now: u64, tp: AckTp) -> bool {
    &&& 0 <= f <= y->Opened_p.frames.len()
    &&& ld_frames(r0, r1, of_kind(y->Opened_p.kind, y->Opened_p.frames.take(f)), now, tp)
    &&& ld_idle(r1, n.q.h3s.conn.ld)
    &&& ld_ok(n.q.h3s.conn.ld) && homed(n.q.h3s.conn.ld, 0)
    &&& stands(h, q, r0, r0.steps.len() as int, n.addrs, 0, x)
    &&& ld_ok(r0) && unreset(r0) && homebody(h, q, x)
    &&& slot_addr(n.addrs, 0) == x
    &&& q.len() > 0 && (q[0] is Opened || q[0] is Refused)
    &&& sync(h, cfg, l, q, r0.now_state(), 0, x)
    &&& r0.now_state().clock <= now
    &&& time_of(h, q) == now
}

/// The same, with recovery's runs (`left_by`; split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_led_cut_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, kc: int, k: int, y: Act)
    -> (res: (Seq<Act>, LdRun, LdRun, int))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        tps_as(led_of(run, units, m + 1).0, ls),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        stayed(h, led_of(run, units, m + 1).0, j, x),
        crate::ending_heard::cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
        leader(led_of(run, units, m + 1).0, j) == c,
        units[m] is Datagram,
        shell_route(run[m], units[m]->Datagram_d, units[m]->Datagram_from) == quic::route::SpecRoute::Existing(c),
        delivered(run[m], c, units[m]->Datagram_d, units[m]->Datagram_from, units[m]->Datagram_now, units[m]->Datagram_rnd, run[m + 1]),
        crate::slot_paths::slot_on_paths(run[m + 1].slots[c]),
        run[m + 1].slots[c].addrs.contains_key(0),
        time_of(h, whole_of(run, units, m)[j]) == run[m].last_now,
        y is Opened && home_act(h, y, x),
        ({
            let (old, new) = (run[m], run[m + 1]);
            let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let (p, n) = (old.slots[c].q, new.slots[c].q);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& p.log.len() <= kc < n.log.len() && n.log[kc] is Got && none_got(n.log, kc + 1)
            &&& k == log_acts(n.log, p.log.len() as int, kc, old.hist.len() as int, draw_ix(old.hist), w.ls[j].acts.len()).len()
            &&& k < xs.len() && xs[k] == y && y->Opened_p == n.log[kc]->Got_p
            &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
            &&& tls_fold(cfg.chains, ls[j].tp, n.log.take(kc)) == tls(h, cfg, ls[j], whole_of(run, units, m)[j])
            &&& tp_is(h, cfg, ls[j], whole_of(run, units, m)[j], ack_tp_in(n.log.take(kc).take(n.log[kc]->Got_seen as int)))
            &&& n.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1)
            &&& quic::conn::conn_ld_ok(n.h3s.conn)
        }),
    ensures
        after_first(whole_of(run, units, m + 1)[j], res.0, moved(res.0, y)),
        strip(res.0) == strip(whole_of(run, units, m)[j]) + strip(led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int).take(k)),
        res.0.len() > 0 && time_of(h, res.0) == run[m].last_now,
        tls(h, cfg, ls[j], res.0) == tls(h, cfg, ls[j], whole_of(run, units, m)[j]),
        left_by(h, cfg, ls[j], res.0, moved(res.0, y), res.3, res.1, res.2, run[m + 1].slots[c], x, run[m].last_now, ack_tp_in(run[m + 1].slots[c].q.log.take(kc).take(run[m + 1].slots[c].q.log[kc]->Got_seen as int))),
{
    hide(server_ok_run);
    let (q2, r0, r1, f) = crate::cut_left::lemma_closing_left(h, cfg, ls, run, units, m, j, x, kc);
    reveal(left_by);
    (q2, r0, r1, f)
}

/// What the call left when it took the closing packet, act `y` of the life's own after its first `k` of the unit: the woven acts up to it,
/// and the period that they ask.
#[verifier::spinoff_prover]
proof fn lemma_led_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, kc: int, k: int, y: Act)
    -> (q2: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        tps_as(led_of(run, units, m + 1).0, ls),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        stayed(h, led_of(run, units, m + 1).0, j, x),
        crate::ending_heard::cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
        leader(led_of(run, units, m + 1).0, j) == c,
        units[m] is Datagram,
        shell_route(run[m], units[m]->Datagram_d, units[m]->Datagram_from) == quic::route::SpecRoute::Existing(c),
        delivered(run[m], c, units[m]->Datagram_d, units[m]->Datagram_from, units[m]->Datagram_now, units[m]->Datagram_rnd, run[m + 1]),
        crate::slot_paths::slot_on_paths(run[m + 1].slots[c]),
        run[m + 1].slots[c].addrs.contains_key(0),
        time_of(h, whole_of(run, units, m)[j]) == run[m].last_now,
        y is Opened && home_act(h, y, x),
        ({
            let (old, new) = (run[m], run[m + 1]);
            let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let (p, n) = (old.slots[c].q, new.slots[c].q);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& p.log.len() <= kc < n.log.len() && n.log[kc] is Got && none_got(n.log, kc + 1)
            &&& k == log_acts(n.log, p.log.len() as int, kc, old.hist.len() as int, draw_ix(old.hist), w.ls[j].acts.len()).len()
            &&& k < xs.len() && xs[k] == y && y->Opened_p == n.log[kc]->Got_p
            &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
            &&& tls_fold(cfg.chains, ls[j].tp, n.log.take(kc)) == tls(h, cfg, ls[j], whole_of(run, units, m)[j])
            &&& tp_is(h, cfg, ls[j], whole_of(run, units, m)[j], ack_tp_in(n.log.take(kc).take(n.log[kc]->Got_seen as int)))
            &&& n.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1)
            &&& quic::conn::conn_ld_ok(n.h3s.conn)
        }),
    ensures
        after_first(whole_of(run, units, m + 1)[j], q2, moved(q2, y)),
        strip(q2) == strip(whole_of(run, units, m)[j]) + strip(led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int).take(k)),
        q2.len() > 0 && time_of(h, q2) == run[m].last_now,
        led_pto(h, cfg, ls[j], q2, moved(q2, y), run[m + 1].slots[c]),
{
    hide(server_ok_run);
    let (s, n) = (run[m].slots[c], run[m + 1].slots[c]);
    let (q2, r0, r1, f) = lemma_led_cut_left(h, cfg, run, units, ls, m, c, j, x, kc, k, y);
    reveal(left_by);
    lemma_led_frames(h, cfg, ls[j], q2, moved(q2, y), f, r0, r1, s, n, x, run[m].last_now, ack_tp_in(n.q.log.take(kc).take(n.q.log[kc]->Got_seen as int)));
    q2
}

/// Life `j`'s whole acts at view `m` are its own, but for loss recovery's.
#[verifier::spinoff_prover]
proof fn lemma_whole_strip(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        strip(whole_of(run, units, m)[j]) == strip(led_of(run, units, m).0.ls[j].acts),
{
    lemma_wholes_upto(h, cfg, run, units, m, m);
    reveal(wholes);
}

/// The acts `q` before the closing packet are those of the life's own up to it, but for loss recovery's: `g` are its whole acts at the view
/// before, `p` its own.
proof fn lemma_led_strip(g: Seq<Act>, p: Seq<Act>, q: Seq<Act>, a: Seq<Act>, v: int, u: int)
    requires
        strip(g) == strip(p),
        p.len() == v <= u <= a.len(),
        p.is_prefix_of(a),
        strip(q) == strip(g) + strip(a.subrange(v, u)),
    ensures
        strip(q) == strip(a.take(u)),
{
    crate::gone_tls::lemma_strip_cat(p, a.subrange(v, u));
    assert(p + a.subrange(v, u) =~= a.take(u));
}

/// ... at the unit `m` of the run.
#[verifier::spinoff_prover]
proof fn lemma_led_own(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int, a: Seq<Act>, q: Seq<Act>, v: int, u: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        went_on(h, run[m], units[m], run[m + 1], led_of(run, units, m).0, led_of(run, units, m + 1).0),
        0 <= j < led_of(run, units, m).0.ls.len(),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(a),
        led_of(run, units, m).0.ls[j].acts.len() == v <= u <= a.len(),
        strip(q) == strip(whole_of(run, units, m)[j]) + strip(a.subrange(v, u)),
    ensures
        strip(q) == strip(a.take(u)),
{
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    assert(w.ls[j].acts.is_prefix_of(a)) by {
        lemma_went_grows(h, run[m], units[m], run[m + 1], w, w1);
        assert(life_grows(w.ls[j], w1.ls[j]));
    }
    lemma_whole_strip(h, cfg, run, units, m, j);
    lemma_led_strip(whole_of(run, units, m)[j], w.ls[j].acts, q, a, v, u);
}

/// ... given what the worlds around it say.
#[verifier::spinoff_prover]
proof fn lemma_led_done(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, a: Seq<Act>, v: int, u: int, x: Addr)
    requires
        ({
            let (w, w1, fs) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, whole_of(run, units, m));
            &&& went_on(h, run[m], units[m], run[m + 1], w, w1)
            &&& seen_at(h, cfg, run[m], w, fs)
            &&& w.who.contains_key(c) && w1.who.contains_key(c) && w1.who[c] == w.who[c] && w.who[c] == j
            &&& 0 <= j < w.ls.len()
            &&& run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c)
            &&& run[m].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
            &&& ls[j].tp == w.ls[j].tp && tps_as(w1, ls)
            &&& counts_seen(h, cfg, ls[j], fs[j], run[m].slots[c], run[m].last_now, x)
            &&& homebody(h, w1.ls[j].acts, x)
            &&& stayed(h, w1, j, x)
            &&& w1.ls[j].acts.is_prefix_of(a)
            &&& led_blind(h, a, v, u, x)
            &&& w.ls[j].acts.len() <= u && u < w1.ls[j].acts.len()
            &&& crate::slot_paths::slot_on_paths(run[m + 1].slots[c])
            &&& run[m + 1].slots[c].addrs.contains_key(0)
            &&& time_of(h, fs[j]) == run[m].last_now && homebody(h, fs[j], x)
        }),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
    ensures
        ended_by(run, units, m, c),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_left(h, cfg, run, units, ls[j], m, c, j, a, v, u),
{
    hide(server_ok_run);
    let (w, w1, fs) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, whole_of(run, units, m));
    let (old, unit, new, l) = (run[m], units[m], run[m + 1], ls[j]);
    let (s, n) = (old.slots[c], new.slots[c]);
    crate::calm::lemma_begun(h, cfg, run, units, m);
    let kc = lemma_led_kc(h, cfg, run, units, ls, m, c, j, a, v, u, x);
    let q2 = lemma_led_cut(h, cfg, run, units, ls, m, c, j, x, kc, u - v, a[u]);
    lemma_unit_of(h, cfg, run, units, m);
    lemma_quiet_now(old, unit, new);
    assert(w1.ls[j].acts.skip(w.ls[j].acts.len() as int).take(u - v) =~= a.subrange(v, u));
    lemma_led_own(h, cfg, run, units, m, j, a, q2, v, u);
    assert(led_place(h, cfg, l, whole_of(run, units, m + 1)[j], q2, a, u, old.last_now, n));
    reveal(led_left);
}

/// The whole life `g` has the closing packet, act `u` of `a`, right after its acts `q`, at time `t`.
pub open spec fn led_place(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, q: Seq<Act>, a: Seq<Act>, u: int, t: u64, n: SpecSlot) -> bool {
    &&& after_first(g, q, moved(q, a[u]))
    &&& strip(q) == strip(a.take(u))
    &&& q.len() > 0 && time_of(h, q) == t
    &&& led_pto(h, cfg, l, q, moved(q, a[u]), n)
}

/// What the unit `m` left of the connection of slot `c`, of life `j`, whose acts are those of `a`: it ended it by the datagram whose packets
/// begin at act `v`, the closing one at `u`.
#[verifier::opaque]
pub open spec fn led_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int, u: int) -> bool {
    let w1 = led_of(run, units, m + 1).0;
    &&& w1.who.contains_key(c) && w1.who[c] == j
    &&& a[u] is Opened
    &&& run[m + 1].last_now == run[m].last_now
    &&& exists|q: Seq<Act>| #[trigger] led_place(h, cfg, l, whole_of(run, units, m + 1)[j], q, a, u, run[m].last_now, run[m + 1].slots[c])
}

/// It was kept for three times the PTO that the call left.
#[verifier::spinoff_prover]
proof fn lemma_led_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int, b: Seq<Act>,
    g: Seq<Act>, v: int, u: int, s: int)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        led_left(h, cfg, run, units, l, m, c, j, b.drop_last(), v, u),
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
        0 <= s < g.len() - 1,
        strip(b.drop_last().take(u)) == strip(g.drop_last().take(s)),
        blank(b.drop_last()[u]) == blank(g.drop_last()[s]),
    ensures
        lasted_for(h, cfg, l, g.drop_last(), s + 1),
{
    let (a, e, f) = (b.drop_last(), g.drop_last(), whole_of(run, units, m + 1)[j]);
    reveal(led_left);
    let (n, t) = (run[m + 1].slots[c], run[m].last_now);
    let q = choose|q: Seq<Act>| #[trigger] led_place(h, cfg, l, f, q, a, u, t, n);
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, b, g);
    assert(e[s] is Opened) by {
        assert(blank(a[u]) == blank(e[s]));
    }
    lemma_first_place(q, a[u], f, e, a.take(u), s);
    reveal(led_pto);
    lemma_lasted_for(h, cfg, l, q, a[u], f, e, s, t, n.q.h3s.conn.v_pto_spec(), run[i].last_now);
}

/// The datagram of the ruling act, in the lives' own acts.
#[verifier::spinoff_prover]
proof fn lemma_led_pair(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    n: int, s: int) -> (r: (int, int))
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        led_last(h, ls[j].acts.drop_last(), n, s),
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
            &&& 0 <= s < g.len() && strip(a.take(u)) == strip(g.take(s)) && blank(a[u]) == blank(g[s])
        }),
{
    hide(server_ok_run);
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    assert(server_ok_run(h, cfg, run, units) && strip(a) == strip(g) && starts(a) && starts(g) && a == led_of(run, units, i).0.ls[j].acts && 0 <= i < units.len()
        && run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed && led_of(run, units, i).0.who.contains_key(c)
        && led_of(run, units, i).0.who[c] == j) by {
        reveal(lift_from);
        reveal(run_told);
    }
    let (v, u) = lemma_led_blind(h, a, g, n, s, x);
    assert(g[n] is Opened && g[s] is Opened && 0 < n < s < g.len()) by {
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
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        led_last(h, ls[j].acts.drop_last(), n, s),
    ensures
        lasted_for(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last()),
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
        lemma_led_ending(h, cfg, run, units, ts, ls, j, x, i, c, m, v, u, n, s);
    }
    v
}

/// ... and the period was over when its state went.
#[verifier::spinoff_prover]
proof fn lemma_led_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int,
    v: int, u: int, s: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_left(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last(), v, u),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(ts[j].acts.drop_last()),
        end_of(run, m, c) <= run[i].last_now,
        0 <= v < ts[j].acts.drop_last().len() && ts[j].acts.drop_last()[v] is Opened && live_act(ts[j].acts.drop_last()[v]),
        0 <= s < ls[j].acts.drop_last().len(),
        strip(ts[j].acts.drop_last().take(u)) == strip(ls[j].acts.drop_last().take(s)),
        blank(ts[j].acts.drop_last()[u]) == blank(ls[j].acts.drop_last()[s]),
    ensures
        lasted_for(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1),
{
    reveal(lift_from);
    lemma_told_run(h, cfg, run, units, ts);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    lemma_led_lasts(h, cfg, run, units, ts, ls[j], m, i, c, j, ts[j].acts, ls[j].acts, v, u, s);
}

/// ... of a connection that the unit which took the datagram ended.
#[verifier::spinoff_prover]
proof fn lemma_led_ending(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int,
    v: int, u: int, n: int, s: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_blind(h, ts[j].acts.drop_last(), v, u, x),
        led_of(run, units, m).0.ls[j].acts.len() <= u,
        0 <= v < ts[j].acts.drop_last().len() && ts[j].acts.drop_last()[v] is Opened && live_act(ts[j].acts.drop_last()[v]),
        0 <= s < ls[j].acts.drop_last().len(),
        strip(ts[j].acts.drop_last().take(u)) == strip(ls[j].acts.drop_last().take(s)),
        blank(ts[j].acts.drop_last()[u]) == blank(ls[j].acts.drop_last()[s]),
    ensures
        lasted_for(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_led_run(h, cfg, run, units, ts, ls, j, x, i, c, m, v, u);
    lemma_unstranded(h, cfg, run, units, ts, ls, j, x, i, c, m);
    lemma_took_why(h, cfg, run, units, ts, ls, j, x, i, c, m);
    if spent(h, cfg, ls[j], ls[j].acts.drop_last()) && numbers_out(h, ls[j].acts.drop_last()) {
        return;
    }
    lemma_lift_sides(h, cfg, run, units, ts, ls, j, x, i, c);
    if end_of(run, m, c) <= run[i].last_now {
        lemma_led_took(h, cfg, run, units, ts, ls, j, x, i, c, m, v, u, s);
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
        lasted_for(h, cfg, m, m.acts.drop_last(), s + 1) || kept_or_why(h, cfg, m, m.acts.drop_last()),
    ensures
        gone_ok(h, cfg, m, m.acts.drop_last()),
{
    hide(spent);
    if spent(h, cfg, m, m.acts.drop_last()) {
        // its numbers are used up: the clause's own ground
        return;
    }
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
    if lasted_for(h, cfg, m, a, s + 1) {
        lemma_by_lasted_for(h, cfg, m, a, s);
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
