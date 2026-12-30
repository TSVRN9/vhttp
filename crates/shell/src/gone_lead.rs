//! A connection ended by a packet that was not the first of its datagram (RFC 9000 §12.2, `closed_led`): as an ACK packet and a
//! CONNECTION_CLOSE in one datagram. Of the datagram's packets before the closing one, one may have ACK frames; the closing one may have
//! them too, in another space. The call did all the frames of the packets before and, of the closing one, those before the one that ended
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
use crate::gone_lift::*;
use crate::gone_told::*;
use crate::decided::{agrees, all_judged};
use crate::gone_alike::*;
use crate::gone_ended::{lemma_cut_sync, lemma_weave_frames, lemma_weave_head};
use crate::gone_lone::{lemma_lone_old, old_facts};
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
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_acts::acts_ok;
use quictls::api_spec::qs_ran::{ack_tp_in, log_ran};
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::tls_fold;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::api_spec::tls_broke::unfed;
#[cfg(verus_keep_ghost)]
use crate::gone_first::{fed_first_app, lemma_led_order};
use quictls::ends::*;
use quictls::glue::TlsCall;
use quictls::qsg::heard_lead::{deaf_but, deaf_frames, lemma_around_one, lemma_lead_last};
use quic::api_spec::ld_path::unreset;
use crate::home_ack::apart_all;
use crate::late::given_too;
use quictls::qsg::heard_one::{lemma_pump_fed, one_got};

verus! {

// =====================================================================================================================
// The shape
// =====================================================================================================================

/// The packet of act `x` has no ACK frame.
pub open spec fn ackless_act(x: Act) -> bool {
    x matches Act::Opened { p, .. } && forall|i: int| 0 <= i < p.frames.len() ==> !((#[trigger] p.frames[i]) is Ack)
}

/// Of the packets `n` to `s` of `a`, only `t`, before `s`, and `s` may have ACK frames, and both only in different packet number spaces.
pub open spec fn one_ack(a: Seq<Act>, n: int, s: int, t: int) -> bool {
    &&& n <= t < s && a[t] is Opened
    &&& forall|i: int| n <= i < s && i != t && !is_rec(#[trigger] a[i]) ==> ackless_act(a[i])
    &&& ackless_act(a[s]) || ackless_act(a[t]) || a[t]->Opened_p.kind != a[s]->Opened_p.kind
}

/// Act `s` of `a` is the last packet taken, and act `n` before it the first of its datagram; all between are that datagram's
/// packets, with ACK frames as `one_ack` says; and, if the first is a 1-RTT packet, a datagram of ours went out after any bytes for TLS
/// before. Bytes for TLS that no datagram followed excuse nothing before an Initial or a Handshake packet.
#[verifier::opaque]
pub open spec fn led_last(a: Seq<Act>, n: int, s: int) -> bool {
    &&& 0 < n < s < a.len() && !works_on(a, s + 1)
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
    &&& forall|i: int| 0 <= i < n && dgram_of(#[trigger] a[i]) is Some ==> dgram_of(a[i]) != dgram_of(a[n])
    &&& forall|i: int| n <= i <= s ==> (#[trigger] a[i]) is Opened && dgram_of(a[i]) == dgram_of(a[n])
    &&& exists|t: int| #[trigger] one_ack(a, n, s, t)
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
    &&& exists|t: int| #[trigger] one_ack(a, v, u, t)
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
    let tg = choose|t: int| #[trigger] one_ack(g, n, s, t);
    let ta = lemma_place(a, g, tg);
    assert(v <= ta < u) by {
        if tg > n {
            lemma_place_order(a, g, n, tg, v, ta);
        } else {
            lemma_back_same(g, tg, n, a, ta);
            if ta != v {
                lemma_back_same_place(a, v, ta);
            }
        }
        lemma_place_order(a, g, tg, s, ta, u);
    }
    assert forall|t: int| v <= t <= u && !is_rec(#[trigger] a[t]) implies a[t] is Opened && dgram_of(a[t]) == dgram_of(a[v]) && (t < u && t != ta ==> ackless_act(
        a[t])) by {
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
        if t < u && t != ta {
            if k == tg {
                lemma_back_same_place(a, t, ta);
            }
            assert(ackless_act(g[k]));
        }
    }
    assert(one_ack(a, v, u, ta)) by {
        assert(a[ta] is Opened) by {
            assert(blank(a[ta]) == blank(g[tg]));
        }
        assert(blank(a[u]) == blank(g[s]) && blank(a[ta]) == blank(g[tg]));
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

/// ... and two of `a` with as much before them are one.
proof fn lemma_back_same_place(a: Seq<Act>, i: int, j: int)
    requires
        0 <= i < a.len() && 0 <= j < a.len(),
        !is_rec(a[i]) && !is_rec(a[j]),
    ensures
        strip(a.take(i)) == strip(a.take(j)) ==> i == j,
{
    if i < j {
        lemma_strip_longer(a, i, j);
    } else if j < i {
        lemma_strip_longer(a, j, i);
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

/// The entries of the packet that may have ACK frames, `tau` of the log's acts, and of the closing one, `w`, and what the others are.
#[verifier::spinoff_prover]
proof fn lemma_log_led(log: Seq<TlsCall>, n: int, at: int, r: int, m: nat, tau: int, w: int, x: Addr, h: Seq<Ev>) -> (e: (int, int))
    requires
        0 <= n <= log.len(),
        ({
            let ys = log_acts(log, n, log.len() as int, at, r, m);
            &&& 0 <= tau < w < ys.len()
            &&& forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened
            &&& forall|t: int| 0 <= t < w && t != tau ==> ackless_act(#[trigger] ys[t])
            &&& forall|t: int| w < t < ys.len() ==> !heard_act(#[trigger] ys[t])
            &&& forall|t: int| 0 <= t <= w ==> home_act(h, #[trigger] ys[t], x)
        }),
    ensures
        n <= e.0 < e.1 < log.len(),
        log[e.0] is Got && log[e.1] is Got,
        forall|v: int| e.1 < v < log.len() ==> !((#[trigger] log[v]) is Got),
        forall|v: int| n <= v < log.len() ==> !((#[trigger] log[v]) is Fed),
        deaf_but(log.take(e.1), n, e.0),
        log_acts(log, n, e.0, at, r, m).len() == tau,
        log_acts(log, n, e.1, at, r, m).len() == w,
        log_acts(log, n, log.len() as int, at, r, m)[tau]->Opened_p == log[e.0]->Got_p,
        log_acts(log, n, log.len() as int, at, r, m)[w]->Opened_p == log[e.1]->Got_p,
{
    let len = log.len() as int;
    let ys = log_acts(log, n, len, at, r, m);
    let kt = lemma_log_at(log, n, len, at, r, m, tau);
    let kc = lemma_log_at(log, n, len, at, r, m, w);
    if kc <= kt {
        lemma_log_longer(log, n, kc, kt, at, r, m);
    }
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
    let c = log.take(kc);
    assert forall|v: int| n <= v < c.len() && v != kt && (#[trigger] c[v]) is Got implies deaf_frames(c[v]->Got_p.frames) by {
        assert(c[v] == log[v]);
        lemma_acts_at(log, n, v, at, r, m, len);
        lemma_acts_at(log, n, v, at, r, m, kc);
        if v < kt {
            lemma_acts_at(log, n, v, at, r, m, kt);
        } else {
            lemma_acts_at(log, n, kt, at, r, m, v);
        }
        let t = log_acts(log, n, v, at, r, m).len() as int;
        assert(ys[t] == act_of(log[v], at, r, seen_acts(log, n, log[v], m)));
        assert(0 <= t < w && t != tau);
        assert(ackless_act(ys[t]) && home_act(h, ys[t], x));
        assert forall|i: int| 0 <= i < log[v]->Got_p.frames.len() implies !((#[trigger] log[v]->Got_p.frames[i]) is Ack) && !(log[v]->Got_p.frames[i] is PathResponse) by {
            assert(ys[t]->Opened_p == log[v]->Got_p);
        }
    }
    (kt, kc)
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

/// The packets `zs` after the acts `q`: nothing sent or decided, and TLS and the clock where they were.
#[verifier::spinoff_prover]
proof fn lemma_opened_only(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, zs: Seq<Act>, x: Addr)
    requires
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
        homebody(h, q, x),
        forall|t: int| 0 <= t < zs.len() ==> (#[trigger] zs[t]) is Opened && home_act(h, zs[t], x),
    ensures
        ({
            let p = put_all(q, zs);
            &&& p.len() == q.len() + zs.len() && p.take(q.len() as int) == q && p[0] == q[0]
            &&& homebody(h, p, x)
            &&& pkts(h, p) == pkts(h, q)
            &&& tls(h, cfg, l, p) == tls(h, cfg, l, q)
            &&& time_of(h, p) == time_of(h, q)
            &&& forall|k: PacketKind, pn: u64| #[trigger] is_acked(p, k, pn) == is_acked(q, k, pn)
            &&& forall|k: PacketKind, pn: u64| #[trigger] is_lost(p, k, pn) == is_lost(q, k, pn)
        }),
    decreases zs.len(),
{
    let p = put_all(q, zs);
    if zs.len() == 0 {
        assert(q.take(q.len() as int) =~= q);
    } else {
        let d = zs.drop_last();
        assert forall|t: int| 0 <= t < d.len() implies (#[trigger] d[t]) is Opened && home_act(h, d[t], x) by {
            assert(d[t] == zs[t]);
        }
        lemma_opened_only(h, cfg, l, q, d, x);
        let a = put_all(q, d);
        let z = zs.last();
        assert(z == zs[zs.len() - 1]);
        let y = moved(a, z);
        assert(p == a.push(y));
        assert(y is Opened && home_act(h, y, x));
        lemma_home_push(h, a, y, x);
        assert(p.drop_last() =~= a && p.last() == y);
        assert(pkts(h, a) + Seq::<Pkt>::empty() =~= pkts(h, a));
        assert(p.take(q.len() as int) =~= a.take(q.len() as int));
        assert(p[0] == a[0]);
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(p, k, pn) == is_acked(a, k, pn) by {
            if is_acked(p, k, pn) {
                let v = choose|v: int| 0 <= v < p.len() && ((#[trigger] p[v]) matches Act::Acked { k: k2, pn: n2, .. } && k2 == k && n2 == pn);
                assert(a[v] == p[v]);
            }
            if is_acked(a, k, pn) {
                let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Acked { k: k2, pn: n2, .. } && k2 == k && n2 == pn);
                assert(p[v] == a[v]);
            }
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(p, k, pn) == is_lost(a, k, pn) by {
            if is_lost(p, k, pn) {
                let v = choose|v: int| 0 <= v < p.len() && ((#[trigger] p[v]) matches Act::Lost { k: k2, pn: n2, .. } && k2 == k && n2 == pn);
                assert(a[v] == p[v]);
            }
            if is_lost(a, k, pn) {
                let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Lost { k: k2, pn: n2, .. } && k2 == k && n2 == pn);
                assert(p[v] == a[v]);
            }
        }
    }
}

/// ... and, with no ACK frame among them, the round trip and what was named too (RFC 9002 §5).
#[verifier::spinoff_prover]
proof fn lemma_quiet_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, zs: Seq<Act>, x: Addr)
    requires
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
        homebody(h, q, x),
        forall|t: int| 0 <= t < zs.len() ==> ackless_act(#[trigger] zs[t]) && home_act(h, zs[t], x),
    ensures
        rtt(h, cfg, l, put_all(q, zs), x) == rtt(h, cfg, l, q, x),
        forall|k: PacketKind| #[trigger] top_named(frames_in(h, put_all(q, zs)), k) == top_named(frames_in(h, q), k),
    decreases zs.len(),
{
    if zs.len() > 0 {
        let d = zs.drop_last();
        assert forall|t: int| 0 <= t < d.len() implies ackless_act(#[trigger] d[t]) && home_act(h, d[t], x) by {
            assert(d[t] == zs[t]);
        }
        lemma_quiet_run(h, cfg, l, q, d, x);
        assert forall|t: int| 0 <= t < d.len() implies (#[trigger] d[t]) is Opened && home_act(h, d[t], x) by {
            assert(ackless_act(d[t]));
        }
        lemma_opened_only(h, cfg, l, q, d, x);
        let a = put_all(q, d);
        let z = zs.last();
        assert(z == zs[zs.len() - 1]);
        let y = moved(a, z);
        let p = put_all(q, zs);
        assert(p == a.push(y));
        assert(p.drop_last() =~= a && p.last() == y);
        lemma_quiet_rtt(h, cfg, l, a, y, y->Opened_p.frames.len() as int, x);
        lemma_home_path(h, cfg, l, a, x);
        assert(rtt(h, cfg, l, p, x) == rtt(h, cfg, l, a, x));
        assert forall|k: PacketKind| #[trigger] top_named(frames_in(h, p), k) == top_named(frames_in(h, a), k) by {
            let t = time_of(h, p);
            let fs = frs(y->Opened_p.kind, y->Opened_p.pn, t, ev_peer(h[y->Opened_at]), y->Opened_p.frames);
            assert(frames_in(h, p) == frames_in(h, a) + fs);
            lemma_top_frs(y->Opened_p.kind, k, y->Opened_p.pn, t, ev_peer(h[y->Opened_at]), t, ev_peer(h[y->Opened_at]), y->Opened_p.frames);
            lemma_top_cat(frames_in(h, a), fs, k);
        }
    }
}

/// Packets put one run after another are put.
proof fn lemma_put_split(q: Seq<Act>, a: Seq<Act>, b: Seq<Act>)
    ensures
        put_all(put_all(q, a), b) == put_all(q, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_put_split(q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

// =====================================================================================================================
// The call
// =====================================================================================================================

/// What the call left: `y` is the closing packet, after the acts `q`.
#[verifier::opaque]
pub open spec fn led_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot) -> bool {
    let p = n.q.h3s.conn.v_pto_spec();
    p == u64::MAX || 3 * p >= ended_for(h, cfg, l, q.push(y), false)
}

/// The packet with ACK frames, after packets without them, leaves the estimate that it leaves after the acts before them.
#[verifier::spinoff_prover]
proof fn lemma_before_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, a: Seq<Act>, y: Act, x: Addr)
    requires
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
        homebody(h, q, x),
        y is Opened && home_act(h, y, x),
        forall|t: int| 0 <= t < a.len() ==> ackless_act(#[trigger] a[t]) && a[t] is Opened && home_act(h, a[t], x),
    ensures
        ({
            let q4 = put_all(q, a.push(y));
            &&& rtt(h, cfg, l, q4, x) == rtt_acked(h, cfg, l, q, moved(q, y), y->Opened_p.frames.len() as int, x)
            &&& q4.len() > 0 && q4[0] == q[0]
            &&& homebody(h, q4, x)
        }),
{
    let c = y->Opened_p.frames.len() as int;
    lemma_quiet_run(h, cfg, l, q, a, x);
    lemma_opened_only(h, cfg, l, q, a, x);
    let q3 = put_all(q, a);
    let (o1, o2) = (moved(q, y), moved(q3, y));
    assert(o1->Opened_p == y->Opened_p && o2->Opened_p == y->Opened_p);
    let k = y->Opened_p.kind;
    assert(top_named(frames_in(h, q3), k) == top_named(frames_in(h, q), k));
    assert(alike(h, cfg, l, q, q3, k, x)) by {
        reveal(alike);
    }
    lemma_alike(h, cfg, l, q, q3, o1, o2, c, x);
    let q4 = q3.push(o2);
    lemma_home_push(h, q3, o2, x);
    lemma_home_path(h, cfg, l, q3, x);
    assert(q4.drop_last() =~= q3 && q4.last() == o2);
    assert(rtt(h, cfg, l, q4, x) == rtt_acked(h, cfg, l, q3, o2, c, x));
    assert(q4[0] == q3[0]);
    let d = a.push(y);
    assert(d.drop_last() =~= a && d.last() == y);
    assert(put_all(q, d) == q4);
}

/// The round trip after the packets before the closing one is the one that the packet with ACK frames, `zs[tau]`, leaves.
#[verifier::spinoff_prover]
proof fn lemma_before_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, zs: Seq<Act>, tau: int, x: Addr)
    requires
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
        homebody(h, q, x),
        0 <= tau < zs.len(),
        forall|t: int| 0 <= t < zs.len() ==> (#[trigger] zs[t]) is Opened && home_act(h, zs[t], x),
        forall|t: int| 0 <= t < zs.len() && t != tau ==> ackless_act(#[trigger] zs[t]),
    ensures
        rtt(h, cfg, l, put_all(q, zs), x) == rtt_acked(h, cfg, l, q, moved(q, zs[tau]), zs[tau]->Opened_p.frames.len() as int, x),
{
    hide(put_all);
    hide(moved);
    hide(rtt);
    hide(rtt_acked);
    let (a, b) = (zs.take(tau), zs.skip(tau + 1));
    let y = zs[tau];
    assert forall|t: int| 0 <= t < a.len() implies ackless_act(#[trigger] a[t]) && a[t] is Opened && home_act(h, a[t], x) by {
        assert(a[t] == zs[t]);
    }
    lemma_before_ack(h, cfg, l, q, a, y, x);
    let d = a.push(y);
    let q4 = put_all(q, d);
    assert forall|t: int| 0 <= t < b.len() implies ackless_act(#[trigger] b[t]) && home_act(h, b[t], x) by {
        assert(b[t] == zs[tau + 1 + t]);
    }
    lemma_quiet_run(h, cfg, l, q4, b, x);
    lemma_put_split(q, d, b);
    assert(d + b =~= zs);
}

/// The frames of the packets before the closing one, one of them perhaps with an ACK frame of another space, leave what is in flight in
/// the closing packet's space where it was.
#[verifier::spinoff_prover]
proof fn lemma_space_kept(e: LdRun, z0: LdRun, z1: LdRun, r0: LdRun, r1: LdRun, xs: Seq<(PacketKind, SpecFrame)>, ys: Seq<(PacketKind, SpecFrame)>,
    k: PacketKind, i: int, now: u64, tp: AckTp, tp2: AckTp)
    requires
        ld_ok(r1) && homed(r1, 0),
        ld_ok(r0) && homed(r0, 0),
        ld_idle(e, z0),
        ld_frames(z0, z1, xs, now, tp),
        ld_idle(z1, r0),
        ld_frames(r0, r1, ys, now, tp2),
        0 <= i < ys.len() && ys[i].1 is Ack && ys[i].0 == k,
        no_answer(xs),
        forall|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]).1 is Ack ==> xs[v].0 != k,
    ensures
        !given_up(e.now_state(), k),
        e.now_state().fl[sp(k)] == r0.now_state().fl[sp(k)],
{
    lemma_frames_live(r0, r1, ys, now, tp2, i);
    lemma_idle_kept(z1, r0, k);
    lemma_frames_kept(z0, z1, xs, k, now, tp);
    lemma_idle_kept(e, z0, k);
}

/// The closing packet `y`'s first `f` frames left the estimate that the acts `q` give, `q` those without recovery's: judged by recovery's
/// own acts up to there, `w`, as by these.
#[verifier::spinoff_prover]
proof fn lemma_close_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, w: Seq<Act>, y: Act, f: int, r0: LdRun, r1: LdRun, m: Map<PathId, Addr>, x: Addr,
    now: u64, tp: AckTp)
    requires
        y is Opened,
        home_act(h, y, x),
        0 <= f <= y->Opened_p.frames.len(),
        ld_frames(r0, r1, of_kind(y->Opened_p.kind, y->Opened_p.frames.take(f)), now, tp),
        ld_ok(r1) && homed(r1, 0),
        stands(h, w, r0, r0.steps.len() as int, m, 0, x),
        ld_ok(r0) && unreset(r0) && homebody(h, w, x) && homebody(h, q, x),
        slot_addr(m, 0) == x,
        w.len() > 0 && (w[0] is Opened || w[0] is Refused),
        q.len() > 0 && (q[0] is Opened || q[0] is Refused),
        sync(h, cfg, l, w, r0.now_state(), 0, x),
        tp_is(h, cfg, l, w, tp),
        r0.now_state().clock <= now,
        time_of(h, w) == now,
        rtt(h, cfg, l, w, x) == rtt(h, cfg, l, q, x),
        pkts(h, w) == pkts(h, q),
        frames_in(h, w) == frames_in(h, q),
        tls(h, cfg, l, w) == tls(h, cfg, l, q),
        time_of(h, w) == time_of(h, q),
        (exists|v: int| 0 <= v < f && (#[trigger] y->Opened_p.frames[v]) is Ack) ==> forall|i: int| 0 <= i < pkts(h, q).len() && (#[trigger] pkts(h, q)[i]).counts
            && pkts(h, q)[i].k == y->Opened_p.kind ==> is_acked(w, pkts(h, q)[i].k, pkts(h, q)[i].pn) == is_acked(q, pkts(h, q)[i].k, pkts(h, q)[i].pn) && is_lost(w,
            pkts(h, q)[i].k, pkts(h, q)[i].pn) == is_lost(q, pkts(h, q)[i].k, pkts(h, q)[i].pn),
    ensures
        r1.now_state().v.rtt[0] == rtt_acked(h, cfg, l, q, cut_to(y, f), f, x),
{
    let c = cut_to(y, f);
    let fs = y->Opened_p.frames;
    assert(c is Opened && c->Opened_p.frames == fs.take(f) && c->Opened_p.kind == y->Opened_p.kind && c->Opened_p.frames.len() == f);
    lemma_left_from(h, cfg, l, w, y, f, r0, r1, m, x, now, tp);
    lemma_left_rtt(h, cfg, l, w, c, r0, r1, x);
    assert(home_act(h, c, x)) by {
        assert(no_reply(fs.take(f))) by {
            assert forall|v: int| 0 <= v < f implies !((#[trigger] fs.take(f)[v]) is PathResponse) by {
                assert(fs.take(f)[v] == fs[v]);
            }
        }
    }
    if exists|v: int| 0 <= v < f && (#[trigger] fs[v]) is Ack {
        assert(alike(h, cfg, l, w, q, c->Opened_p.kind, x)) by {
            reveal(alike);
        }
        lemma_alike(h, cfg, l, w, q, c, c, f, x);
    } else {
        assert forall|v: int| 0 <= v < c->Opened_p.frames.len() implies !((#[trigger] c->Opened_p.frames[v]) is Ack) by {
            assert(c->Opened_p.frames[v] == fs[v]);
        }
        lemma_quiet_rtt(h, cfg, l, w, c, f, x);
        lemma_quiet_rtt(h, cfg, l, q, c, f, x);
    }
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

/// The histories that the call went through, its log's entry `kt` a packet, and `kc` the last: to `z0`, the frames of `kt`'s packet to `z1`,
/// to `r0`, the first `f` frames of `kc`'s to `r1`, and on by no frame.
#[verifier::spinoff_prover]
proof fn lemma_call_hist(s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>, now: u64, kt: int, kc: int) -> (r: (LdRun, LdRun, LdRun,
    LdRun, int))
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        !(n.q.h3s.conn.v_phase_spec() is Open),
        s.q.h3s.conn.rs is Some,
        quictls::qsg::went::lone(s.q, 0),
        s.q.h3s.conn.now <= now,
        s.q.log.len() <= kt < kc < n.q.log.len(),
        n.q.log[kt] is Got && n.q.log[kc] is Got,
        forall|v: int| kc < v < n.q.log.len() ==> !((#[trigger] n.q.log[v]) is Got),
        forall|v: int| s.q.log.len() <= v < n.q.log.len() ==> !((#[trigger] n.q.log[v]) is Fed),
        deaf_but(n.q.log.take(kc), s.q.log.len() as int, kt),
        n.q.log[kt]->Got_seen <= kt,
    ensures
        ({
            let (z0, z1, r0, r1, f) = r;
            let (e, log) = (s.q.h3s.conn.ld, n.q.log);
            let (pt, pc) = (log[kt]->Got_p, log[kc]->Got_p);
            let tp_t = ack_tp_in(log.take(log[kt]->Got_seen as int));
            let tp_c = quictls::qsg::heard_lead::quictls_tp(log.take(kc), log[kc]->Got_seen);
            &&& 0 <= f <= pc.frames.len()
            &&& log_ran(e, r0, log.take(kc), s.q.log.len(), now)
            &&& ld_idle(e, z0) && ld_frames(z0, z1, of_kind(pt.kind, pt.frames), now, tp_t) && ld_idle(z1, r0)
            &&& ld_frames(e, z1, of_kind(pt.kind, pt.frames), now, tp_t)
            &&& ld_frames(r0, r1, of_kind(pc.kind, pc.frames.take(f)), now, tp_c)
            &&& ld_idle(r1, n.q.h3s.conn.ld)
            &&& ld_ok(z1) && homed(z1, 0) && ld_ok(r0) && homed(r0, 0) && ld_ok(r1) && homed(r1, 0)
            &&& ld_ok(n.q.h3s.conn.ld) && homed(n.q.h3s.conn.ld, 0)
            &&& r0.now_state().v.rtt[0] == z1.now_state().v.rtt[0]
        }),
        n.q.h3s.conn.hs.peer_tp == s.q.h3s.conn.hs.peer_tp,
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        quictls::api_spec::qs_gone::timer_told(s.q),
{
    let (n0, log, e) = (s.q.log.len() as int, n.q.log, s.q.h3s.conn.ld);
    crate::heard_step::lemma_receive_rx(s.q, d, 0, now, rnd, n.q, ev);
    assert(log_ext(s.q.log, log)) by {
        reveal(crate::heard_step::rx_stepped);
        reveal(quictls::api_spec::qs_heard::log_by);
    }
    assert(unfed(s.q.log, log)) by {
        reveal(unfed);
    }
    lemma_first_homed(s.q, n.q, d, rnd, ev, now);
    let (r0, r1, f) = lemma_lead_last(s.q, d, 0, now, rnd, n.q, ev, kc);
    let b = log.take(kc);
    assert(clamped(now, s.q.h3s.conn.now) == now);
    assert(b[kt] == log[kt] && b.take(kt) =~= log.take(kt));
    let (z0, z1) = lemma_around_one(e, r0, b, n0 as nat, kt, now);
    let pt = log[kt]->Got_p;
    let seen_t = log[kt]->Got_seen as int;
    assert(log.take(kt).take(seen_t) =~= log.take(seen_t));
    let tp_t = ack_tp_in(log.take(seen_t));
    assert(quictls::qsg::heard_lead::quictls_tp(b.take(kt), b[kt]->Got_seen) == tp_t);
    let xs = of_kind(pt.kind, pt.frames);
    let none = Seq::<(PacketKind, SpecFrame)>::empty();
    lemma_frames_nil(e, z0, none, now, tp_t);
    lemma_frames_cat(e, z0, z1, none, xs, now, tp_t);
    assert(none + xs =~= xs);
    // the histories in between are what the call's is, as far as each
    assert(ld_ok(n.q.h3s.conn.ld)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    assert(ld_ok(r1) && homed(r1, 0)) by {
        reveal(ld_idle);
        lemma_prefix_run(r1, n.q.h3s.conn.ld);
    }
    let pc = log[kc]->Got_p;
    lemma_frames_grew(r0, r1, of_kind(pc.kind, pc.frames.take(f)), now, quictls::qsg::heard_lead::quictls_tp(b, log[kc]->Got_seen));
    lemma_part(r0, r1);
    assert(ld_ok(z1) && homed(z1, 0)) by {
        reveal(ld_idle);
        lemma_prefix_run(z1, r0);
    }
    assert(r0.now_state().v.rtt[0] == z1.now_state().v.rtt[0]) by {
        let (i, j) = (z1.steps.len() as int, r0.steps.len() as int);
        assert(z1.now_state() == r0.at(i) && 0 <= i <= j && forall|v: int| i <= v < j ==> no_frames((#[trigger] r0.steps[v]).act)) by {
            reveal(ld_idle);
            lemma_prefix_run(z1, r0);
        }
        lemma_idle_rtt(r0, i, j);
        assert(r0.at(j) == r0.now_state());
    }
    (z0, z1, r0, r1, f)
}

/// The estimate after the packets before the closing one, the `tau`th alone perhaps with ACK frames: `z1`'s.
#[verifier::spinoff_prover]
proof fn lemma_call_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, zs: Seq<Act>, tau: int, z1: LdRun, now: u64, x: Addr, tp: AckTp,
    p: SpecPlain)
    requires
        0 <= tau < zs.len(),
        forall|t: int| 0 <= t < zs.len() ==> (#[trigger] zs[t]) is Opened && home_act(h, zs[t], x),
        forall|t: int| 0 <= t < zs.len() && t != tau ==> ackless_act(#[trigger] zs[t]),
        zs[tau]->Opened_p == p,
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.ld.now_state().clock <= now,
        ld_frames(s.q.h3s.conn.ld, z1, of_kind(p.kind, p.frames), now, tp),
        ld_ok(z1) && homed(z1, 0),
        tp_is(h, cfg, l, q, tp),
    ensures
        z1.now_state().v.rtt[0] == rtt(h, cfg, l, put_all(q, zs), x),
{
    let e = s.q.h3s.conn.ld;
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(crate::home_pto::seen_all(h, cfg, l, q, e, s.addrs, x) && sync(h, cfg, l, q, e.now_state(), 0, x) && q.len() > 0 && (q[0] is Opened
        || q[0] is Refused)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    lemma_before_close(h, cfg, l, q, zs, tau, x);
    let yt = moved(q, zs[tau]);
    let c = p.frames.len() as int;
    assert(yt is Opened && yt->Opened_p == p && home_act(h, yt, x));
    assert(p.frames.take(c) =~= p.frames);
    lemma_left(h, cfg, l, q, yt, c, e, z1, s.addrs, x, now, tp);
    lemma_left_rtt(h, cfg, l, q, cut_to(yt, c), e, z1, x);
    assert(cut_to(yt, c) == yt);
}

/// The estimate that the closing packet's first `f` frames left: recovery's own acts before it, `wa`, judge its ACK frames as the acts
/// `q2` do (RFC 9002 A.7).
#[verifier::spinoff_prover]
proof fn lemma_call_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, ys: Seq<Act>, w: int, log: Seq<TlsCall>, said: tls::api_spec::SpecTls,
    z0: LdRun, z1: LdRun, r0: LdRun, r1: LdRun, xs: Seq<(PacketKind, SpecFrame)>, f: int, pc: SpecPlain, now: u64, x: Addr, at: int, rd: int, cnt: nat,
    kc: int, tp_t: AckTp, tp_c: AckTp)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        all_judged(h, q),
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        s.q.log.len() <= kc <= log.len(),
        log.take(s.q.log.len() as int) == s.q.log,
        forall|v: int| s.q.log.len() <= v < log.len() ==> !((#[trigger] log[v]) is Fed),
        acts_ok(cfg.chains, l.tp, log),
        ran_ok(log, said),
        said.cfg == cfg.chains && said.tp == l.tp,
        ys == log_acts(log, s.q.log.len() as int, log.len() as int, at, rd, cnt),
        log_acts(log, s.q.log.len() as int, kc, at, rd, cnt).len() == w,
        0 <= w < ys.len(),
        forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened,
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        ys[w]->Opened_p == pc,
        0 <= f <= pc.frames.len(),
        log_ran(s.q.h3s.conn.ld, r0, log.take(kc), s.q.log.len(), now),
        ld_idle(s.q.h3s.conn.ld, z0) && ld_frames(z0, z1, xs, now, tp_t) && ld_idle(z1, r0),
        ld_frames(r0, r1, of_kind(pc.kind, pc.frames.take(f)), now, tp_c),
        ld_ok(r0) && homed(r0, 0) && ld_ok(r1) && homed(r1, 0),
        r0.now_state().v.rtt[0] == rtt(h, cfg, l, put_all(q, ys.take(w)), x),
        (exists|v: int| 0 <= v < f && (#[trigger] pc.frames[v]) is Ack) ==> no_answer(xs) && forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1 is Ack
            ==> xs[i].0 != pc.kind,
        tp_is(h, cfg, l, q, tp_c),
    ensures
        ({
            let q2 = put_all(q, ys.take(w));
            r1.now_state().v.rtt[0] == rtt_acked(h, cfg, l, q2, cut_to(moved(q2, ys[w]), f), f, x)
        }),
{
    let e = s.q.h3s.conn.ld;
    let o = e.steps.len() as int;
    let zs = ys.take(w);
    let q2 = put_all(q, zs);
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(q.len() > 0 && (q[0] is Opened || q[0] is Refused)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    assert forall|t: int| 0 <= t < zs.len() implies (#[trigger] zs[t]) is Opened && home_act(h, zs[t], x) by {
        assert(zs[t] == ys[t]);
    }
    lemma_opened_only(h, cfg, l, q, zs, x);
    let wa = lemma_call_woven(h, cfg, l, q, s, ys, w, log, said, r0, now, x, at, rd, cnt, kc);
    let y = moved(q2, ys[w]);
    assert(y is Opened && y->Opened_p == pc && home_act(h, y, x));
    assert(tp_is(h, cfg, l, wa, tp_c));
    if exists|v: int| 0 <= v < f && (#[trigger] pc.frames[v]) is Ack {
        let v = choose|v: int| 0 <= v < f && (#[trigger] pc.frames[v]) is Ack;
        let cf = of_kind(pc.kind, pc.frames.take(f));
        assert(cf[v] == (pc.kind, pc.frames[v]));
        lemma_space_kept(e, z0, z1, r0, r1, xs, cf, pc.kind, v, now, tp_t, tp_c);
        assert(stands(h, q, e, o, s.addrs, 0, x)) by {
            reveal(counts_seen);
            reveal(crate::home_pto::seen_all);
        }
        lemma_same_decided(h, q, q2, wa, e, r0, s.addrs, x, pc.kind);
    }
    lemma_close_rtt(h, cfg, l, q2, wa, y, f, r0, r1, s.addrs, x, now, tp_c);
}

/// Recovery's own acts before the call's log entry `kc`, woven with the packets taken until then: they stand at `r0`, and are the acts
/// without recovery's, `q2`, in all but what recovery decided.
#[verifier::spinoff_prover]
proof fn lemma_call_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, ys: Seq<Act>, w: int, log: Seq<TlsCall>, said: tls::api_spec::SpecTls,
    r0: LdRun, now: u64, x: Addr, at: int, rd: int, cnt: nat, kc: int) -> (wa: Seq<Act>)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        all_judged(h, q),
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        s.q.log.len() <= kc <= log.len(),
        log.take(s.q.log.len() as int) == s.q.log,
        forall|v: int| s.q.log.len() <= v < log.len() ==> !((#[trigger] log[v]) is Fed),
        acts_ok(cfg.chains, l.tp, log),
        ran_ok(log, said),
        said.cfg == cfg.chains && said.tp == l.tp,
        ys == log_acts(log, s.q.log.len() as int, log.len() as int, at, rd, cnt),
        log_acts(log, s.q.log.len() as int, kc, at, rd, cnt).len() == w,
        0 <= w < ys.len(),
        forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened,
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        log_ran(s.q.h3s.conn.ld, r0, log.take(kc), s.q.log.len(), now),
        ld_ok(r0) && homed(r0, 0),
        r0.now_state().v.rtt[0] == rtt(h, cfg, l, put_all(q, ys.take(w)), x),
    ensures
        ({
            let q2 = put_all(q, ys.take(w));
            let e = s.q.h3s.conn.ld;
            &&& stands(h, wa, r0, r0.steps.len() as int, s.addrs, 0, x)
            &&& all_judged(h, wa)
            &&& ld_ok(r0) && unreset(r0) && homebody(h, wa, x) && homebody(h, q2, x)
            &&& slot_addr(s.addrs, 0) == x
            &&& wa.len() > 0 && (wa[0] is Opened || wa[0] is Refused)
            &&& q2.len() > 0 && (q2[0] is Opened || q2[0] is Refused)
            &&& wa.len() >= q.len() && wa.take(q.len() as int) == q
            &&& sync(h, cfg, l, wa, r0.now_state(), 0, x)
            &&& r0.now_state().clock <= now
            &&& time_of(h, wa) == now && time_of(h, q2) == now
            &&& rtt(h, cfg, l, wa, x) == rtt(h, cfg, l, q2, x)
            &&& pkts(h, wa) == pkts(h, q2)
            &&& frames_in(h, wa) == frames_in(h, q2)
            &&& tls(h, cfg, l, wa) == tls(h, cfg, l, q2)
            &&& tls(h, cfg, l, q2) == tls(h, cfg, l, q)
        }),
{
    let (n0, e) = (s.q.log.len() as int, s.q.h3s.conn.ld);
    let zs = ys.take(w);
    let q2 = put_all(q, zs);
    lemma_call_taken(h, cfg, l, q, s, zs, now, x, ys, w);
    assert(clamped(now, s.q.h3s.conn.now) == now);
    let wa = lemma_call_cut(h, cfg, l, q, s, ys, log, said, r0, now, x, at, rd, cnt, kc);
    lemma_call_same(h, cfg, l, q, q2, wa, ys, w, r0, s.addrs, e.steps.len() as int);
    lemma_fold_unfed(cfg.chains, l.tp, log, n0, kc);
    assert(tls(h, cfg, l, wa) == tls(h, cfg, l, q2));
    assert(rtt(h, cfg, l, wa, x) == rtt(h, cfg, l, q2, x)) by {
        reveal(sync);
    }
    wa
}

/// The packets before the closing one leave the client's side as it was.
#[verifier::spinoff_prover]
proof fn lemma_call_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, zs: Seq<Act>, now: u64, x: Addr, ys: Seq<Act>, w: int)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        0 <= w < ys.len() && zs == ys.take(w),
        forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened,
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
    ensures
        ({
            let q2 = put_all(q, zs);
            &&& homebody(h, q2, x)
            &&& q2.len() > 0 && (q2[0] is Opened || q2[0] is Refused)
            &&& tls(h, cfg, l, q2) == tls(h, cfg, l, q)
            &&& time_of(h, q2) == now
            &&& pkts(h, q2) == pkts(h, q)
        }),
{
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(q.len() > 0 && (q[0] is Opened || q[0] is Refused)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    assert forall|t: int| 0 <= t < zs.len() implies (#[trigger] zs[t]) is Opened && home_act(h, zs[t], x) by {
        assert(zs[t] == ys[t]);
    }
    lemma_opened_only(h, cfg, l, q, zs, x);
}

/// Packets all from the client's address leave one path.
proof fn lemma_all_home(h: Seq<Ev>, ys: Seq<Act>, x: Addr)
    requires
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
    ensures
        homebody(h, ys, x),
{
    reveal(homebody);
}

/// What the slot before the call says of the acts before it, as `lemma_cut_sync` asks it.
#[verifier::spinoff_prover]
proof fn lemma_old_say(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
    ensures
        home_slot(h, cfg, l, s, q, now, x),
        sents(s.q.h3s.conn.ld.steps).len() == flights(h, q).len(),
        agrees(q, s.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int),
        tied(sents(s.q.h3s.conn.ld.steps), flights(h, q), s.addrs),
        apart_all(pkts(h, q)),
        homebody(h, q, x),
        given_too(h, cfg, l, q, s.q.h3s.conn.ld.now_state()),
        q.len() > 0,
{
    lemma_lone_old(h, cfg, l, q, s, now, x);
    reveal(old_facts);
    assert(q.len() > 0) by {
        reveal(home_slot);
    }
}

/// Recovery's own acts before the entry `kc`, by `lemma_cut_sync`.
#[verifier::spinoff_prover]
proof fn lemma_call_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, ys: Seq<Act>, log: Seq<TlsCall>, said: tls::api_spec::SpecTls,
    r0: LdRun, now: u64, x: Addr, at: int, rd: int, cnt: nat, kc: int) -> (wa: Seq<Act>)
    requires
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        all_judged(h, q),
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        s.q.log.len() <= kc <= log.len(),
        log.take(s.q.log.len() as int) == s.q.log,
        forall|v: int| s.q.log.len() <= v < log.len() ==> !((#[trigger] log[v]) is Fed),
        acts_ok(cfg.chains, l.tp, log),
        ran_ok(log, said),
        said.cfg == cfg.chains && said.tp == l.tp,
        ys == log_acts(log, s.q.log.len() as int, log.len() as int, at, rd, cnt),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        log_ran(s.q.h3s.conn.ld, r0, log.take(kc), s.q.log.len(), clamped(now, s.q.h3s.conn.now)),
        ld_ok(r0) && homed(r0, 0),
    ensures
        ({
            let n = log_acts(log, s.q.log.len() as int, kc, at, rd, cnt).len() as int;
            &&& wa == weave(r0, s.addrs, false, s.q.h3s.conn.ld.steps.len() as int, q, ys, n)
            &&& n <= ys.len()
        }),
        stands(h, wa, r0, r0.steps.len() as int, s.addrs, 0, x),
        all_judged(h, wa),
        homebody(h, wa, x),
        ld_ok(r0) && unreset(r0),
        slot_addr(s.addrs, 0) == x,
        wa.len() > 0 && (wa[0] is Opened || wa[0] is Refused),
        sync(h, cfg, l, wa, r0.now_state(), 0, x),
        r0.now_state().clock <= now,
        time_of(h, wa) == now,
        pkts(h, wa) == pkts(h, q),
        tls(h, cfg, l, wa) == tls_fold(cfg.chains, l.tp, log.take(kc)),
        q.len() > 0,
{
    let e = s.q.h3s.conn.ld;
    lemma_old_say(h, cfg, l, q, s, now, x);
    lemma_all_home(h, ys, x);
    let r = lemma_cut_sync(h, cfg, l, s, q, ys, log, r0, said, now, x, at, rd, cnt, kc);
    r
}

/// ... woven, they have the frames of the packets and begin with the acts before.
proof fn lemma_call_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, q2: Seq<Act>, wa: Seq<Act>, ys: Seq<Act>, w: int, r0: LdRun, addrs: Map<PathId, Addr>,
    o: int)
    requires
        q.len() > 0,
        0 <= w <= ys.len(),
        q2 == put_all(q, ys.take(w)),
        wa == weave(r0, addrs, false, o, q, ys, w),
    ensures
        frames_in(h, wa) == frames_in(h, q2),
        time_of(h, wa) == time_of(h, q2),
        wa.len() >= q.len() && wa.take(q.len() as int) == q,
{
    lemma_weave_frames(h, r0, addrs, o, q, ys, w);
    lemma_weave_head(r0, addrs, o, q, ys, w);
}

/// Acts that stand where `q` did for space `k`, after `q`, say of its packets what `q2`, which decided nothing more than `q`, says.
#[verifier::spinoff_prover]
proof fn lemma_same_decided(h: Seq<Ev>, q: Seq<Act>, q2: Seq<Act>, wa: Seq<Act>, e: LdRun, r0: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind)
    requires
        stands(h, q, e, e.steps.len() as int, m, 0, x),
        stands(h, wa, r0, r0.steps.len() as int, m, 0, x),
        all_judged(h, wa),
        wa.len() >= q.len() && wa.take(q.len() as int) == q,
        !given_up(e.now_state(), k),
        e.now_state().fl[sp(k)] == r0.now_state().fl[sp(k)],
        pkts(h, q2) == pkts(h, q),
        forall|k2: PacketKind, pn: u64| #[trigger] is_acked(q2, k2, pn) == is_acked(q, k2, pn),
        forall|k2: PacketKind, pn: u64| #[trigger] is_lost(q2, k2, pn) == is_lost(q, k2, pn),
    ensures
        forall|i: int| 0 <= i < pkts(h, q2).len() && (#[trigger] pkts(h, q2)[i]).counts && pkts(h, q2)[i].k == k ==> is_acked(wa, pkts(h, q2)[i].k, pkts(h, q2)[
            i].pn) == is_acked(q2, pkts(h, q2)[i].k, pkts(h, q2)[i].pn) && is_lost(wa, pkts(h, q2)[i].k, pkts(h, q2)[i].pn) == is_lost(q2, pkts(h, q2)[i].k,
            pkts(h, q2)[i].pn),
{
    assert forall|i: int| 0 <= i < pkts(h, q2).len() && (#[trigger] pkts(h, q2)[i]).counts && pkts(h, q2)[i].k == k implies is_acked(wa, pkts(h, q2)[i].k,
        pkts(h, q2)[i].pn) == is_acked(q2, pkts(h, q2)[i].k, pkts(h, q2)[i].pn) && is_lost(wa, pkts(h, q2)[i].k, pkts(h, q2)[i].pn) == is_lost(q2, pkts(h, q2)[
        i].k, pkts(h, q2)[i].pn) by {
        lemma_no_more(h, q, wa, e, r0, m, x, k, i);
    }
}

/// The datagram's call: of the log's acts `ys`, `tau` is the packet before the closing one, `w`, that may have ACK frames.
#[verifier::spinoff_prover]
proof fn lemma_led_call(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, s: SpecSlot, n: SpecSlot, d: Seq<u8>, rnd: SpecRand, ev: Seq<AppEvent>, now: u64,
    x: Addr, ys: Seq<Act>, at: int, rd: int, cnt: nat, tau: int, w: int)
    requires
        receive_step(s.q, d, 0, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        !(n.q.h3s.conn.v_phase_spec() is Open),
        s.q.log.len() <= n.q.log.len(),
        ys == log_acts(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, rd, cnt),
        0 <= tau < w < ys.len(),
        forall|t: int| 0 <= t <= w ==> (#[trigger] ys[t]) is Opened,
        forall|t: int| 0 <= t < w && t != tau ==> ackless_act(#[trigger] ys[t]),
        ackless_act(ys[w]) || ackless_act(ys[tau]) || ys[tau]->Opened_p.kind != ys[w]->Opened_p.kind,
        forall|t: int| w < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        counts_seen(h, cfg, l, q, s, now, x),
        s.q.h3s.conn.now <= now && s.q.h3s.conn.ld.now_state().clock <= now,
        s.q.h3s.conn.rs is Some,
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        all_judged(h, q),
        pkts_told(n.q),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        ended_in(s.q.h3s.conn, n.q.h3s.conn, now, false),
        led_pto(h, cfg, l, put_all(q, ys.take(w)), moved(put_all(q, ys.take(w)), ys[w]), n),
{
    let (n0, log) = (s.q.log.len() as int, n.q.log);
    let (kt, kc) = lemma_log_led(log, n0, at, rd, cnt, tau, w, x, h);
    crate::heard_step::lemma_receive_rx(s.q, d, 0, now, rnd, n.q, ev);
    assert(log_ext(s.q.log, log) && log.take(n0) == s.q.log && acts_ok(cfg.chains, l.tp, log) && ran_ok(log, n.q.tls) && n.q.tls.cfg == cfg.chains
        && n.q.tls.tp == l.tp) by {
        reveal(crate::heard_step::rx_stepped);
        reveal(quictls::api_spec::qs_heard::log_by);
        reveal(log_ext);
        assert(log.take(n0) =~= s.q.log);
    }
    lemma_first_ends(s.q, n.q, d, 0, rnd, ev, now);
    lemma_slot_log(h, cfg, l, q, s.q, n.q, d, rnd, ev, now, kt);
    lemma_slot_log(h, cfg, l, q, s.q, n.q, d, rnd, ev, now, kc);
    lemma_slot_lone(h, cfg, l, q, s, now, x);
    let (z0, z1, r0, r1, f) = lemma_call_hist(s, n, d, rnd, ev, now, kt, kc);
    let (pt, pc) = (log[kt]->Got_p, log[kc]->Got_p);
    let seen_c = log[kc]->Got_seen as int;
    assert(log.take(kc).take(seen_c) =~= log.take(seen_c));
    let tp_t = ack_tp_in(log.take(log[kt]->Got_seen as int));
    let tp_c = quictls::qsg::heard_lead::quictls_tp(log.take(kc), log[kc]->Got_seen);
    assert(tp_c == ack_tp_in(log.take(seen_c)));
    let zs = ys.take(w);
    let q2 = put_all(q, zs);
    assert forall|t: int| 0 <= t < zs.len() implies (#[trigger] zs[t]) is Opened && home_act(h, zs[t], x) by {
        assert(zs[t] == ys[t]);
    }
    assert forall|t: int| 0 <= t < zs.len() && t != tau implies ackless_act(#[trigger] zs[t]) by {
        assert(zs[t] == ys[t]);
    }
    assert(zs[tau] == ys[tau]);
    lemma_call_before(h, cfg, l, q, s, zs, tau, z1, now, x, tp_t, pt);
    let xs = of_kind(pt.kind, pt.frames);
    if exists|v: int| 0 <= v < f && (#[trigger] pc.frames[v]) is Ack {
        assert(!ackless_act(ys[w]));
        assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1 is Ack implies xs[i].0 != pc.kind by {
            assert(xs[i] == (pt.kind, pt.frames[i]));
        }
        assert(home_act(h, ys[tau], x));
        assert(no_answer(xs)) by {
            assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]).1 is PathResponse) by {
                assert(xs[i] == (pt.kind, pt.frames[i]));
            }
        }
    }
    lemma_call_close(h, cfg, l, q, s, ys, w, log, n.q.tls, z0, z1, r0, r1, xs, f, pc, now, x, at, rd, cnt, kc, tp_t, tp_c);
    lemma_counts_told(h, cfg, l, q, s, now, x);
    assert(q.len() > 0 && (q[0] is Opened || q[0] is Refused)) by {
        reveal(counts_seen);
        reveal(home_slot);
    }
    lemma_opened_only(h, cfg, l, q, zs, x);
    let y = moved(q2, ys[w]);
    assert(y is Opened && y->Opened_p == pc && home_act(h, y, x));
    assert(n.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q2).1)) by {
        let (a, z) = (s.q.h3s.conn, n.q.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(a);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_mad_spec(z);
        reveal(counts_seen);
        reveal(home_slot);
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
    lemma_led_period(h, cfg, l, q2, y, f, s, n, r1, x);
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
        v == w.ls[j].acts.len() ==> exists|t: int| #[trigger] one_ack(ys, 0, u - w.ls[j].acts.len(), t),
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
    ensures
        0 <= u - len < ys.len(),
        dgram_of(a[v]) == Some(at),
        v <= len && v < u,
        forall|t: int| len <= t < b.len() ==> !((#[trigger] b[t]) is Sent),
        forall|t: int| 0 <= t <= u - len ==> (#[trigger] ys[t]) is Opened,
        v == len ==> exists|t: int| #[trigger] one_ack(ys, 0, u - len, t),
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
        !(unit is Transmit),
        forall|t: int| v <= t < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[t]) is Sent),
        forall|t: int| v <= t <= u ==> (#[trigger] w2.ls[j].acts[t]) is Opened && home_act(h, w2.ls[j].acts[t], x),
        ended_in(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, old.last_now, false),
        led_pto(h, cfg, l, put_all(fs[j], w2.ls[j].acts.subrange(v, u)), moved(put_all(fs[j], w2.ls[j].acts.subrange(v, u)), w2.ls[j].acts[u]), new.slots[c]),
{
    let ys = lemma_led_shape(h, old, unit, new, w, w2, c, j, x, a, v, u);
    let (len, at, rd) = (w.ls[j].acts.len() as int, heard_at(old, unit, w, c), draw_ix(old.hist));
    match unit {
        Unit::Datagram { d, from, now, rnd } => {
            lemma_led_unit_dgram(h, cfg, l, old, unit, new, w, w2, fs, c, j, x, ys, at, rd, u - len);
            assert forall|t: int| v <= t <= u implies (#[trigger] w2.ls[j].acts[t]) is Opened && home_act(h, w2.ls[j].acts[t], x) by {
                if t < u {
                    assert(ys.take(u - len)[t - len] == w2.ls[j].acts.subrange(len, u)[t - len]);
                }
                assert(ys[t - len] == w2.ls[j].acts[t]);
            }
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
        exists|t: int| #[trigger] one_ack(ys, 0, z, t),
        forall|t: int| z < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        pkts_told(new.slots[c].q),
        crate::slot_paths::slot_on_paths(new.slots[c]),
        new.slots[c].addrs.contains_key(0),
    ensures
        ended_in(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, old.last_now, false),
        led_pto(h, cfg, l, put_all(fs[j], ys.take(z)), moved(put_all(fs[j], ys.take(z)), ys[z]), new.slots[c]),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let len = w.ls[j].acts.len() as int;
    lemma_dgram_before(h, cfg, l, old, unit, new, w, w2, fs, c, j, x);
    match unit {
        Unit::Datagram { d, from, now, rnd } => {
            lemma_led_dgram(h, cfg, l, fs[j], old, c, d, from, now, rnd, new, x, ys, at, rd, len as nat, z);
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

/// The datagram's call: the log's acts `ys` begin with its packets, the closing one `z`th, the acts `q` of the life before them.
#[verifier::spinoff_prover]
proof fn lemma_led_dgram(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand,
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
        exists|t: int| #[trigger] one_ack(ys, 0, z, t),
        forall|t: int| z < t < ys.len() ==> !heard_act(#[trigger] ys[t]),
        forall|t: int| 0 <= t < ys.len() ==> home_act(h, #[trigger] ys[t], x),
        counts_seen(h, cfg, l, q, old.slots[c], now, x),
        old.slots[c].q.h3s.conn.now <= now && old.slots[c].q.h3s.conn.ld.now_state().clock <= now,
        old.slots[c].q.h3s.conn.rs is Some,
        old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
        all_judged(h, q),
        pkts_told(new.slots[c].q),
        crate::slot_paths::slot_on_paths(new.slots[c]),
        new.slots[c].addrs.contains_key(0),
    ensures
        ended_in(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, now, false),
        led_pto(h, cfg, l, put_all(q, ys.take(z)), moved(put_all(q, ys.take(z)), ys[z]), new.slots[c]),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let tau = choose|t: int| #[trigger] one_ack(ys, 0, z, t);
    assert forall|t: int| 0 <= t < z && t != tau implies ackless_act(#[trigger] ys[t]) by {
        assert(ys[t] is Opened);
    }
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
    assert(path == 0) by {
        reveal(counts_seen);
        reveal(home_slot);
        assert(one_addr(s.addrs, 0, x));
        assert(s.addrs.contains_key(0));
    }
    lemma_led_call(h, cfg, l, q, s, n, d, rnd, ev, now, x, ys, at, rd, len, tau, z);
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
        v == len ==> exists|t: int| #[trigger] one_ack(ys, 0, u - len, t),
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
    assert forall|t: int| 0 <= t <= u - len implies (#[trigger] ys[t]) is Opened by {
        assert(b[len + t] == ys[t] && a[len + t] == b[len + t]);
        assert(!is_rec(a[len + t]));
    }
    if v == len {
        let ta = choose|t: int| #[trigger] one_ack(a, v, u, t);
        let tau = ta - len;
        assert forall|i: int| 0 <= i <= u - len implies #[trigger] ys[i] == a[len + i] by {
            assert(b[len + i] == ys[i] && a[len + i] == b[len + i]);
        }
        assert(one_ack(ys, 0, u - len, tau)) by {
            assert forall|i: int| 0 <= i < u - len && i != tau && !is_rec(#[trigger] ys[i]) implies ackless_act(ys[i]) by {
                assert(ys[i] == a[len + i]);
            }
            assert(ys[tau] == a[ta] && ys[u - len] == a[u]);
        }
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
    lemma_led_done(h, cfg, run, units, ls[j], m, c, j, a, v, u, x);
}

/// What the unit that ended the connection by that datagram did: `b` the life's acts after it, `q` those before.
#[verifier::opaque]
pub open spec fn unit_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, unit: Unit, new: SpecServer, q: Seq<Act>, b: Seq<Act>, c: ConnId, v: int, u: int,
    x: Addr) -> bool {
    let q2 = put_all(q, b.subrange(v, u));
    &&& !(unit is Observe)
    // it took a datagram, so wove no polls of its own
    &&& !(unit is Transmit)
    &&& forall|t: int| v <= t < b.len() ==> !((#[trigger] b[t]) is Sent)
    &&& forall|t: int| v <= t <= u ==> (#[trigger] b[t]) is Opened && home_act(h, b[t], x)
    &&& ended_in(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, old.last_now, false)
    &&& led_pto(h, cfg, l, q2, moved(q2, b[u]), new.slots[c])
}

/// ... given what the worlds around it say.
#[verifier::spinoff_prover]
proof fn lemma_led_done(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int, u: int, x: Addr)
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
            &&& l.tp == w.ls[j].tp
            &&& counts_seen(h, cfg, l, fs[j], run[m].slots[c], run[m].last_now, x)
            &&& homebody(h, w1.ls[j].acts, x)
            &&& stayed(h, w1, j, x)
            &&& w1.ls[j].acts.is_prefix_of(a)
            &&& led_blind(h, a, v, u, x)
            &&& w.ls[j].acts.len() <= u && u < w1.ls[j].acts.len()
            &&& pkts_told(run[m + 1].slots[c].q)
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
        led_left(h, cfg, run, units, l, m, c, j, a, v, u),
{
    hide(server_ok_run);
    let (w, w1, fs) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, whole_of(run, units, m));
    assert(unit_left(h, cfg, l, run[m], units[m], run[m + 1], fs[j], w1.ls[j].acts, c, v, u, x) && v == w.ls[j].acts.len()) by {
        lemma_led_unit(h, cfg, l, run[m], units[m], run[m + 1], w, w1, fs, c, j, x, a, v, u);
        reveal(unit_left);
    }
    assert(w.ls[j].acts.len() > 0 && a[v] == w1.ls[j].acts[v] && 0 < v < u < a.len()) by {
        reveal(led_blind);
    }
    lemma_led_tail(h, cfg, run, units, l, m, c, j, a, v, u, x);
}

/// ... given what the unit did to its connection.
#[verifier::spinoff_prover]
proof fn lemma_led_tail(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int, u: int, x: Addr)
    requires
        ({
            let (w, w1, q) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, whole_of(run, units, m)[j]);
            let b = w1.ls[j].acts;
            &&& w1.who.contains_key(c) && w1.who[c] == j
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.len() == v
            &&& 0 < v < u < b.len() && u < a.len() && b.is_prefix_of(a)
            &&& time_of(h, q) == run[m].last_now && homebody(h, q, x)
            &&& unit_left(h, cfg, l, run[m], units[m], run[m + 1], q, b, c, v, u, x)
        }),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ended_by(run, units, m, c),
        led_left(h, cfg, run, units, l, m, c, j, a, v, u),
{
    hide(server_ok_run);
    reveal(unit_left);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    lemma_unit_of(h, cfg, run, units, m);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
    lemma_left_say(h, cfg, run, units, l, m, c, j, a, v, u, x);
}

/// ... as `led_left` says it.
#[verifier::spinoff_prover]
proof fn lemma_left_say(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int, u: int, x: Addr)
    requires
        ({
            let (w1, q) = (led_of(run, units, m + 1).0, whole_of(run, units, m)[j]);
            let b = w1.ls[j].acts;
            &&& w1.who.contains_key(c) && w1.who[c] == j
            &&& 0 < v < u < b.len() && u < a.len() && b.is_prefix_of(a)
            &&& forall|t: int| v <= t < b.len() ==> !((#[trigger] b[t]) is Sent)
            &&& forall|t: int| v <= t <= u ==> (#[trigger] b[t]) is Opened && home_act(h, b[t], x)
            &&& q.len() > 0 && (q[0] is Opened || q[0] is Refused) && time_of(h, q) == run[m].last_now && homebody(h, q, x)
            &&& whole_of(run, units, m + 1)[j] == put_all(q, b.skip(v))
            &&& run[m + 1].last_now == run[m].last_now
            &&& led_pto(h, cfg, l, put_all(q, b.subrange(v, u)), moved(put_all(q, b.subrange(v, u)), b[u]), run[m + 1].slots[c])
        }),
    ensures
        led_left(h, cfg, run, units, l, m, c, j, a, v, u),
{
    let b = led_of(run, units, m + 1).0.ls[j].acts;
    let q = whole_of(run, units, m)[j];
    assert(a.subrange(v, u) =~= b.subrange(v, u) && a[u] == b[u]);
    assert forall|t: int| v <= t <= u implies (#[trigger] a[t]) is Opened && home_act(h, a[t], x) by {
        assert(a[t] == b[t]);
    }
    let zs = a.subrange(v, u);
    assert forall|t: int| 0 <= t < zs.len() implies (#[trigger] zs[t]) is Opened && home_act(h, zs[t], x) by {
        assert(zs[t] == a[v + t]);
    }
    lemma_opened_only(h, cfg, l, q, zs, x);
    assert(b.skip(v).take(u - v) =~= zs);
    assert forall|t: int| 0 <= t < b.skip(v).len() implies !((#[trigger] b.skip(v)[t]) is Sent) by {
        assert(b.skip(v)[t] == b[v + t]);
    }
    assert(b.skip(v)[u - v] == a[u]);
    reveal(led_left);
}

/// What the unit `m` left of the connection of slot `c`, of life `j`, whose acts are those of `a`: it ended it by the datagram whose packets
/// begin at act `v`, the closing one at `u`.
#[verifier::opaque]
pub open spec fn led_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, a: Seq<Act>, v: int, u: int) -> bool {
    let (w1, q) = (led_of(run, units, m + 1).0, whole_of(run, units, m)[j]);
    let xs = w1.ls[j].acts.skip(v);
    let q2 = put_all(q, a.subrange(v, u));
    &&& w1.who.contains_key(c) && w1.who[c] == j
    &&& 0 < v < u < w1.ls[j].acts.len() && u < a.len()
    &&& a.subrange(v, u) == xs.take(u - v) && xs[u - v] == a[u]
    &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
    &&& forall|t: int| v <= t <= u ==> (#[trigger] a[t]) is Opened
    &&& q.len() > 0 && (q[0] is Opened || q[0] is Refused) && time_of(h, q) == run[m].last_now
    &&& time_of(h, q2) == run[m].last_now && q2.len() >= q.len()
    &&& whole_of(run, units, m + 1)[j] == put_all(q, xs)
    &&& run[m + 1].last_now == run[m].last_now
    &&& led_pto(h, cfg, l, q2, moved(q2, a[u]), run[m + 1].slots[c])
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
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (a, e, q, f) = (b.drop_last(), g.drop_last(), whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let xs = w1.ls[j].acts.skip(v);
    reveal(led_left);
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, b, g);
    assert(a.take(v) =~= w.ls[j].acts);
    let zs = a.subrange(v, u);
    let rest = xs.skip(u - v);
    let q2 = put_all(q, zs);
    lemma_put_split(q, zs, rest);
    assert(zs + rest =~= xs);
    assert(strip(q2) == strip(a.take(u))) by {
        lemma_put_all_strip(q, zs);
        crate::gone_tls::lemma_strip_cat(a.take(v), zs);
        assert(a.take(v) + zs =~= a.take(u));
    }
    assert(rest.len() > 0 && rest[0] == a[u]);
    assert(a[u] is Opened && e[s] is Opened) by {
        assert(blank(a[u]) == blank(e[s]));
    }
    assert forall|t: int| 0 <= t < rest.len() implies !((#[trigger] rest[t]) is Sent) by {
        assert(rest[t] == xs[u - v + t]);
    }
    lemma_first_place(q2, rest, e, a.take(u), s);
    reveal(led_pto);
    lemma_lasted_for(h, cfg, l, q2, rest, e, s, run[m].last_now, run[m + 1].slots[c].q.h3s.conn.v_pto_spec(), run[i].last_now);
}

/// Why its state went: it was kept that long, or one of `gone_took`'s other grounds.
#[verifier::spinoff_prover]
proof fn lemma_led_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    n: int, s: int) -> (v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        led_last(ls[j].acts.drop_last(), n, s),
    ensures
        lasted_for(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int),
{
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    assert(server_ok_run(h, cfg, run, units) && strip(a) == strip(g) && starts(g) && a == led_of(run, units, i).0.ls[j].acts && 0 <= i < units.len()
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
        lasted_for(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int),
{
    lemma_led_run(h, cfg, run, units, ts, ls, j, x, i, c, m, v, u);
    lemma_unstranded(h, cfg, run, units, ts, ls, j, x, i, c, m);
    lemma_took_why(h, cfg, run, units, ts, ls, j, x, i, c, m);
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
        lasted_for(h, cfg, m, m.acts.drop_last(), s + 1) || kept_or_why(h, cfg, m, m.acts.drop_last(), m.acts.last()->Gone_at),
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
