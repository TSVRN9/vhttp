//! The key generation of each connection over its life (master clause B4, `master::gens_led`; RFC 9001 §6.1, §6.2), by induction over the run:
//! it is the last one the life's acts used, or the next, begun by the client in a datagram received (`gens_told`). quictls says what each step
//! does to it (`updates_by`, `lemma_transmit_went`). An update of ours comes after the handshake and the acknowledgment of a packet sent in the
//! last generation (`phase.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead_worn::*;
use crate::came::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::key_early::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::phase::*;
use crate::recovered::chain_of;
use crate::sealed::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::datagram::{PathId, SpecOutPacket};
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::*;
use quictls::api_spec::qs_held::{installed, log_ext};
use quictls::api_spec::qs_kp::qs_updated;
use quictls::api_spec::qs_sealed::*;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
use quictls::qsg::recs::last_dgram;
use quictls::updates::*;
use tls::flight::Level;

verus! {

// =====================================================================================================================
// The invariant
// =====================================================================================================================

/// The connection has its 1-RTT keys, or none yet.
pub open spec fn unforgot(q: SpecQuicServer) -> bool {
    q.kp is Some || !installed(q.log, Level::OneRtt)
}

/// The client began the generation `g` in a datagram that came.
pub open spec fn begun_in(h: Seq<Ev>, log: Seq<TlsCall>, g: nat) -> bool {
    exists|at: int| 0 <= at < h.len() && (#[trigger] h[at]) is Recv && began(log, ev_data(h[at]), g)
}

/// One of the acts `a` sent a packet in the generation `g`.
pub open spec fn sent_in(a: Seq<Act>, g: nat) -> bool {
    exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent && has_gen(a[i], g)
}

/// The generation `s.0` in terms of the last used, `n`.
pub open spec fn led_by(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, s: (nat, Option<u64>, bool), n: nat) -> bool {
    &&& gens_by(Seq::empty(), log, s.0)
    &&& n <= s.0 <= n + 1
    &&& s.0 == n + 1 ==> s.1 is None && s.2 && begun_in(h, log, s.0)
    &&& s.1 is Some ==> sent_in(a, s.0)
}

/// The generation of the connection `q`, open or over, whose life did `a`; and `a` sent what `q` logged, each packet of the key phase in it.
#[verifier::opaque]
pub open spec fn gens_told(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer) -> bool {
    shaped(a) && kp_installed(q) && sents(a) == sent_log(q) && (unforgot(q) ==> led_by(h, a, q.log, kp_sum(q.kp), gen_used(a)) && in_phase(
        a,
        kp_sum(q.kp),
    ))
}

/// So of every connection.
#[verifier::opaque]
pub open spec fn slots_led(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> gens_told(s.hist, w.ls[w.who[c]].acts, s.slots[c].q) && early_told(s.hist, w.ls[w.who[c]].acts,
        s.slots[c].q) && worn_told(s.hist, w.owner, w.who[c], w.ls[w.who[c]].acts, s.slots[c].q)
}

// =====================================================================================================================
// Acts
// =====================================================================================================================

/// What was used stays used, and acts that send nothing add only what was opened.
pub proof fn lemma_used_on(a: Seq<Act>, b: Seq<Act>)
    requires
        crate::recs::unsent(a, b),
    ensures
        gen_got(a) <= gen_got(b),
        gen_sent(b) == gen_sent(a),
        shaped(a) ==> shaped(b),
        forall|g: nat| #[trigger] sent_in(a, g) ==> sent_in(b, g),
    decreases b.len(),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == #[trigger] b[i] by {
        assert(b.take(a.len() as int)[i] == b[i]);
    }
    assert(shaped(a) ==> shaped(b)) by {
        if shaped(a) {
            assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> shape_ok(ps, gens)) by {
                assert(i < a.len() ==> a[i] == b[i]);
            }
        }
    }
    assert forall|g: nat| #[trigger] sent_in(a, g) implies sent_in(b, g) by {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent && has_gen(a[i], g);
        assert(b[i] == a[i]);
    }
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(crate::recs::unsent(a, c)) by {
            assert(a =~= c.take(a.len() as int));
            assert forall|i: int| a.len() <= i < c.len() implies !(#[trigger] c[i] is Sent) by {
                assert(c[i] == b[i]);
            }
        }
        lemma_used_on(a, c);
        assert(!(b[b.len() - 1] is Sent));
    }
}

/// One datagram more.
pub proof fn lemma_used_push(a: Seq<Act>, x: Act)
    requires
        x is Sent,
        shaped(a),
        shape_ok(x->Sent_ps, x->Sent_gens),
    ensures
        shaped(a.push(x)),
        gen_used(a.push(x)) == if x->Sent_ps.last().kind is OneRtt && x->Sent_gens.last() > gen_used(a) {
            x->Sent_gens.last()
        } else {
            gen_used(a)
        },
        forall|g: nat| #[trigger] sent_in(a, g) ==> sent_in(a.push(x), g),
        x->Sent_ps.last().kind is OneRtt ==> sent_in(a.push(x), x->Sent_gens.last()),
{
    let b = a.push(x);
    assert(b[a.len() as int] == x);
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> shape_ok(ps, gens)) by {
        assert(i < a.len() ==> a[i] == b[i]);
    }
    assert(b.drop_last() =~= a);
    assert forall|g: nat| #[trigger] sent_in(a, g) implies sent_in(b, g) by {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent && has_gen(a[i], g);
        assert(b[i] == a[i]);
    }
    if x->Sent_ps.last().kind is OneRtt {
        let n = x->Sent_ps.len() - 1;
        assert(x->Sent_ps[n].kind is OneRtt && x->Sent_gens[n] == x->Sent_gens.last());
        assert(has_gen(b[a.len() as int], x->Sent_gens.last()));
    }
}

// =====================================================================================================================
// The steps of a connection
// =====================================================================================================================

pub proof fn lemma_begun_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<TlsCall>, b: Seq<TlsCall>, g: nat)
    requires
        begun_in(h, a, g),
        h.is_prefix_of(h2),
        log_ext(a, b),
    ensures
        begun_in(h2, b, g),
{
    let at = choose|at: int| 0 <= at < h.len() && (#[trigger] h[at]) is Recv && began(a, ev_data(h[at]), g);
    assert(h2[at] == h[at]);
    lemma_began_ext(a, b, ev_data(h[at]), g);
}

/// Every step but `transmit`.
proof fn lemma_quiet(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        gens_told(h, l.acts, p),
        h.is_prefix_of(h2),
        crate::recs::unsent(l.acts, m.acts),
        updates_by(p, q, d),
        d matches Some(x) ==> exists|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv && ev_data(h2[at]) == x,
        told_by(h2, cfg.chains, m, q.log),
        sents(m.acts) == sent_log(q),
    ensures
        gens_told(h2, m.acts, q),
{
    reveal(gens_told);
    let (a, b) = (l.acts, m.acts);
    lemma_used_on(a, b);
    assert(kp_went(p.kp, p.log, q.kp, q.log, d));
    lemma_went_kept(p, q, d);
    if unforgot(q) {
        let (s, t) = (kp_sum(p.kp), kp_sum(q.kp));
        assert(gens_by(Seq::empty(), q.log, t.0)) by {
            lemma_gens_on(p, q, d);
        }
        crate::heard_fold::lemma_gen_got(h2, cfg, m, q.log, t.0);
        lemma_phase_on(a, b, s);
        if s != t {
            lemma_from_none(b, t.0);
        }
        if t.0 == gen_used(b) + 1 {
            if s == t {
                lemma_begun_on(h, h2, p.log, q.log, s.0);
            } else {
                let at = choose|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv && ev_data(h2[at]) == d->Some_0;
                assert(began(q.log, ev_data(h2[at]), t.0)) by {
                    reveal(kp_went);
                }
            }
        }
    }
}

/// `kp_went` as `lemma_quiet` reads it.
proof fn lemma_went_kept(p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        kp_went(p.kp, p.log, q.kp, q.log, d),
        kp_installed(p),
    ensures
        log_ext(p.log, q.log),
        kp_installed(q),
        unforgot(q) ==> unforgot(p),
        unforgot(q) ==> kp_sum(q.kp) == kp_sum(p.kp) || sum_turned(kp_sum(p.kp), kp_sum(q.kp)) && d is Some,
{
    reveal(kp_went);
    if installed(p.log, Level::OneRtt) {
        quictls::api_spec::qs_held::lemma_ext_installed(p.log, q.log, Level::OneRtt);
    }
}

proof fn lemma_gens_on(p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        kp_went(p.kp, p.log, q.kp, q.log, d),
        gens_by(Seq::empty(), p.log, kp_sum(p.kp).0),
        kp_sum(p.kp).0 <= kp_sum(q.kp).0,
        unforgot(q),
    ensures
        gens_by(Seq::empty(), q.log, kp_sum(q.kp).0),
{
    reveal(kp_went);
    quictls::updates::lemma_gens_cat(Seq::empty(), p.log, q.log, kp_sum(p.kp).0, kp_sum(q.kp).0);
}

/// What a transmit does to the generation `s` of the last used `n`: `v` is that of the packets, `t` the one after, `one` whether a 1-RTT packet
/// is among them.
proof fn lemma_sum_sent(s: (nat, Option<u64>, bool), v: (nat, Option<u64>, bool), t: (nat, Option<u64>, bool), n: nat, one: bool)
    requires
        n <= s.0 <= n + 1,
        s.0 == n + 1 ==> s.1 is None && s.2,
        v == s || s.1 is Some && v.0 == s.0 + 1 && one,
        t.0 == v.0,
        !one ==> t == v,
    ensures
        ({
            let n2 = if one && v.0 > n { v.0 } else { n };
            &&& n2 <= t.0 <= n2 + 1
            &&& t.0 == n2 + 1 ==> !one && t == s
        }),
{
}

proof fn lemma_by_more(log: Seq<TlsCall>, s: nat, t: nat)
    requires
        gens_by(Seq::empty(), log, s),
        s <= t,
    ensures
        gens_by(Seq::empty(), log, t),
{
    reveal(gens_by);
    assert forall|i: int| 0 <= i < log.len() implies gen_by(#[trigger] log[i], t) by {
        assert(gen_by(log[i], s));
    }
}

/// A transmit that sent the datagram `x`.
#[verifier::spinoff_prover]
proof fn lemma_sent(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, at: int)
    requires
        gens_told(h, a, p),
        transmit_step(p, now, q, Some(path), out),
    ensures
        gens_told(h, a.push(Act::Sent { at, ps: last_dgram(q).packets, gens: gens_from(p, now, last_dgram(q).packets) }), q),
{
    reveal(gens_told);
    let ps = last_dgram(q).packets;
    let gens = gens_from(p, now, ps);
    let x = Act::Sent { at, ps, gens };
    let b = a.push(x);
    lemma_transmit_shape(p, now, q, path, out);
    lemma_used_push(a, x);
    lemma_transmit_went(p, now, q, Some(path), out);
    quictls::qsg::sends::lemma_sent_transmit(p, now, q, Some(path), out);
    lemma_sents_push(a, x, p, q);
    let v = qs_updated(p, now, true);
    if unforgot(q) {
        assert(unforgot(p));
        let (s, u, t, n) = (kp_sum(p.kp), kp_sum(v.kp), kp_sum(q.kp), gen_used(a));
        let k = ps.len() - 1;
        assert(has_1rtt(ps) == (ps.last().kind is OneRtt)) by {
            if has_1rtt(ps) {
                let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt;
                assert(i == k);
            } else {
                assert(!(ps[k].kind is OneRtt));
            }
        }
        assert(gens.last() == gen_now(v.kp, ps[k].kind));
        assert(ps.last().kind is OneRtt ==> gens.last() == u.0);
        if q.kp is Some {
            lemma_sum_sent(s, u, t, n, has_1rtt(ps));
            lemma_by_more(p.log, s.0, t.0);
            assert(quic::api_spec::p4d_pipe::pn_inv(q.h3s.conn)) by {
                reveal(transmit_step);
            }
            if u != s {
                lemma_from_none(a, u.0);
            }
            quictls::worn_out::lemma_transmit_spent(p, now, q, Some(path), out);
            assert(ps.last().kind is OneRtt ==> has_one_rtt(ps)) by {
                assert(ps[k] == ps.last());
            }
            lemma_phase_sent(a, x, p, q, u, t);
        } else {
            // no 1-RTT keys yet
            assert(p.kp is None);
            assert(!(ps.last().kind is OneRtt)) by {
                lemma_under_keys(p, now, q, path, out);
                assert(ps[k] == ps.last());
            }
            lemma_from_new(a, x, None, 0);
        }
    }
}

/// The transmit that gave none.
proof fn lemma_unsent_poll(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, out: Seq<u8>)
    requires
        gens_told(h, a, p),
        transmit_step(p, now, q, None, out),
    ensures
        gens_told(h, a, q),
{
    reveal(gens_told);
    lemma_transmit_went(p, now, q, None, out);
    quictls::qsg::sends::lemma_sent_transmit(p, now, q, None, out);
}

pub proof fn lemma_under_keys(p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        transmit_step(p, now, q, Some(path), out),
    ensures
        forall|j: int| 0 <= j < last_dgram(q).packets.len() && (#[trigger] last_dgram(q).packets[j]).kind is OneRtt ==> qs_updated(p, now, true).kp is Some,
{
    reveal(transmit_step);
    reveal(tx_sealed);
}

/// What B4 says of the datagram of a transmit, over a history `h` that goes on from `h0`.
#[verifier::spinoff_prover]
proof fn lemma_dgram_led(h0: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId,
    out: Seq<u8>)
    requires
        gens_told(h0, a, p),
        h0.is_prefix_of(h),
        forall|at: int| 0 <= at < h0.len() && (#[trigger] h[at]) is Recv ==> ev_now(h[at]) <= time_of(h, a),
        told_by(h, cfg.chains, Life { acts: a, ..l }, p.log),
        p.tls.cfg == cfg.chains && p.tls.tp == l.tp,
        ran_ok(p.log, p.tls),
        q.log == p.log,
        transmit_step(p, now, q, Some(path), out),
    ensures
        gens_led(h, cfg, l, a, last_dgram(q).packets, gens_from(p, now, last_dgram(q).packets)),
{
    let ps = last_dgram(q).packets;
    let gens = gens_from(p, now, ps);
    let v = qs_updated(p, now, true);
    lemma_transmit_shape(p, now, q, path, out);
    lemma_transmit_went(p, now, q, Some(path), out);
    lemma_under_keys(p, now, q, path, out);
    assert forall|j: int| 0 <= j < ps.len() implies gen_ok(h, cfg, l, a, #[trigger] ps[j], gens[j]) by {
        if ps[j].kind is OneRtt {
            assert(v.kp is Some);
            assert(gens[j] == kp_sum(v.kp).0);
            lemma_led_one(h0, h, cfg, l, a, p, kp_sum(v.kp));
        }
    }
}

/// The generation `v` that a transmit from `p` seals in may be used.
#[verifier::spinoff_prover]
proof fn lemma_led_one(h0: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecQuicServer, v: (nat, Option<u64>, bool))
    requires
        gens_told(h0, a, p),
        p.kp is Some,
        h0.is_prefix_of(h),
        forall|at: int| 0 <= at < h0.len() && (#[trigger] h[at]) is Recv ==> ev_now(h[at]) <= time_of(h, a),
        told_by(h, cfg.chains, Life { acts: a, ..l }, p.log),
        p.tls.cfg == cfg.chains && p.tls.tp == l.tp,
        ran_ok(p.log, p.tls),
        v == kp_sum(p.kp) || kp_sum(p.kp).1 is Some && v.0 == kp_sum(p.kp).0 + 1 && p.tls.hs.phase is Complete && exists|x: u64| #[trigger]
            quictls::api_spec::qs_sealed::acked_since(p, x),
    ensures
        ({
            let n = gen_used(a);
            v.0 == n || v.0 == n + 1 && (hs_complete(h, cfg, l, a) && gen_acked(h, a, n) || exists|at: int, off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, at, off, seen, v.0))
        }),
{
    hide(authentic);
    reveal(gens_told);
    let (s, n) = (kp_sum(p.kp), gen_used(a));
    if v.0 != n {
        if v.0 == s.0 {
            let at = choose|at: int| 0 <= at < h0.len() && (#[trigger] h0[at]) is Recv && began(p.log, ev_data(h0[at]), s.0);
            assert(h[at] == h0[at]);
            crate::heard_fold::lemma_began(h, cfg, l, a, p.log, at, s.0);
        } else {
            let x = choose|x: u64| #[trigger] quictls::api_spec::qs_sealed::acked_since(p, x);
            lemma_acked(h, cfg, l, a, p, x);
            crate::heard_fold::lemma_hs_done(h, cfg, l, a, p);
        }
    }
}

// =====================================================================================================================
// The clock
// =====================================================================================================================

/// The clock does not go back.
pub proof fn lemma_clock_rises(h: Seq<Ev>, i: int, j: int)
    requires
        one_clock(h),
        0 <= i <= j < h.len(),
        h[i] is Clock,
    ensures
        h[tick_of(h, j)] is Clock,
        ev_now(h[i]) <= ev_now(h[tick_of(h, j)]),
    decreases j,
{
    if i < j {
        lemma_clock_rises(h, i, j - 1);
        assert(clock_ok(h, j));
    } else if i == 0 {
        assert(clock_ok(h, 0));
    }
}

/// What came by the time `a` is done came by the time of `time_of`.
pub proof fn lemma_time_is(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
    ensures
        time_of(h, a) == match last_tick(a) {
            Some(t) => ev_now(h[t]),
            None => ev_now(h[if a[0] is Opened { a[0]->Opened_at } else { a[0]->Refused_at }]),
        },
    decreases a.len(),
{
    if a.len() > 1 {
        lemma_time_is(h, a.drop_last());
    } else {
        assert(a.last() == a[0]);
        assert(last_tick(a.drop_last()) is None);
    }
}

/// A life not over has the time of whatever has come, `h0` of the history `h`.
#[verifier::spinoff_prover]
pub proof fn lemma_came_by(h0: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, at: int)
    requires
        one_clock(h),
        h0.is_prefix_of(h),
        ticks_ok(h0, l),
        !over(l),
        all_came(h0, cfg, l),
        l.acts.is_prefix_of(b),
        forall|i: int| l.acts.len() <= i < b.len() ==> !(#[trigger] b[i] is Tick),
        0 <= at < h0.len() && h[at] is Recv,
    ensures
        ev_now(h[at]) <= time_of(h, b),
{
    let a = l.acts;
    let z = born(l);
    assert forall|i: int| 0 <= i < h0.len() implies h0[i] == #[trigger] h[i] by {
        assert(h.take(h0.len() as int)[i] == h[i]);
    }
    assert(h0[z] is Recv) by {
        reveal(all_came);
        assert(came(h0, cfg, l, a.take(0), a[0]));
    }
    assert(b[0] == a[0]) by {
        assert(b.take(a.len() as int)[0] == b[0]);
    }
    lemma_no_ticks(a, b);
    lemma_time_is(h, b);
    lemma_tick_last(a);
    assert(clock_ok(h, at));
    assert(clock_ok(h, z));
    let (n, y) = (h0.len() - 1, tick_of(h, at));
    lemma_tick_low(h, at);
    lemma_tick_low(h, z);
    lemma_tick_low(h, n);
    lemma_clock_rises(h, y, n);
    let c = tick_of(h, n);
    if let Some(t) = last_tick(a) {
        let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (Act::Tick { at: t }) && forall|m: int| k < m < a.len() ==> !(
        #[trigger] a[m] is Tick);
        assert(h0[t] is Clock);
        if c > z {
            assert(h0[c] is Clock);
            assert(ticked(l, c));
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: c });
            assert(i <= k);
            assert(c <= t);
            lemma_clock_rises(h, c, t);
        } else {
            lemma_clock_rises(h, c, t);
        }
    } else {
        if c > z {
            assert(h0[c] is Clock);
            assert(ticked(l, c));
        }
        assert(c < z) by {
            assert(h[z] is Recv);
        }
        lemma_clock_rises(h, c, z);
    }
}

pub proof fn lemma_tick_low(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        0 <= tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_tick_low(h, at - 1);
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// What a unit that does not send for it does to slot `c`: `updates_by`, given a datagram that came.
pub open spec fn slot_went(h2: Seq<Ev>, p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>) -> bool {
    &&& updates_by(p, q, d)
    &&& d matches Some(x) ==> exists|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv && ev_data(h2[at]) == x
}

proof fn lemma_slot_same(h2: Seq<Ev>, p: SpecQuicServer)
    ensures
        slot_went(h2, p, p, None),
{
    lemma_went_refl(p.kp, p.log, None);
}

/// A datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_dgram_went(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId) -> (x: Option<Seq<u8>>)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        slot_went(new.hist, old.slots[c].q, new.slots[c].q, x),
{
    hide(updates_by);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_slot_same(new.hist, p);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            lemma_update_step(p, q);
            let n = old.hist.len() as int;
            assert(new.hist[n] is Recv && ev_data(new.hist[n]) == d);
            Some(d)
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
            lemma_update_step(p, q);
            None
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
            None
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
            None
        },
    }
}

/// One unit, on a slot it does not send for.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_went(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, w: World) -> (x: Option<Seq<u8>>)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u matches Unit::Transmit { slot, .. } && slot == c),
        stash_told(old.hist, w.owner, w.who[c], old.slots[c]),
    ensures
        slot_went(new.hist, old.slots[c].q, new.slots[c].q, x),
        !(u is Datagram || u is Pump) ==> x is None,
{
    hide(updates_by);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_slot_same(new.hist, p);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_went(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => {
            if e == c {
                let tail = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
                lemma_update_step(p, q);
            }
            None
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_update_step(p, q);
            }
            None
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_update_step(p, q);
                let x = quictls::updates::stashed(p);
                if let Some(d) = x {
                    let at = choose|at: int| #[trigger] kept_at(old.hist, w.owner, w.who[c], old.slots[c], at);
                    assert(new.hist.take(old.hist.len() as int)[at] == new.hist[at]);
                }
                x
            } else {
                None
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            None
        },
        Unit::Slot { c: e } => {
            if e == c {
                lemma_call_went(p, q);
            }
            None
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                lemma_update_step(p, q);
            }
            None
        },
        _ => None,
    }
}

/// The shell's own calls.
proof fn lemma_call_went(p: SpecQuicServer, q: SpecQuicServer)
    requires
        shell_moved(p, q),
    ensures
        updates_by(p, q, None),
{
    hide(updates_by);
    lemma_update_step(p, q);
    if shell_answered(p, q) {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
            #[trigger] respond_step(p, id, resp, fin, q, ev, r);
        assert(respond_step(p, id, resp, fin, q, ev, r));
    }
}

/// A life just begun.
#[verifier::spinoff_prover]
proof fn lemma_born_led(old: SpecServer, u: Unit, new: SpecServer, cfg: SpecConfig, c: ConnId, m: Life)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        crate::recs::unsent(Seq::empty(), m.acts),
        told_by(new.hist, cfg.chains, m, new.slots[c].q.log),
        sents(m.acts) == sent_log(new.slots[c].q),
        quictls::api_spec::qs_rest::rest_ok(new.slots[c].q),
    ensures
        gens_told(new.hist, m.acts, new.slots[c].q),
        early_told(new.hist, m.acts, new.slots[c].q),
{
    reveal(gens_told);
    let q = new.slots[c].q;
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_accept_installed(d, 0, now, r, tp, q, ev);
    lemma_used_on(Seq::empty(), m.acts);
    if unforgot(q) {
        lemma_accept_gens(d, 0, now, r, tp, q, ev);
        crate::heard_fold::lemma_gen_got(new.hist, cfg, m, q.log, 0);
        lemma_from_on(Seq::empty(), m.acts, None, 0);
    }
    lemma_accept_early(d, 0, now, r, tp, q, ev);
    assert(kp_rx(q.kp) =~= Seq::<(u64, nat)>::empty());
    lemma_early_born(new.hist, cfg, m, q);
}

/// The states of a transmit unit, up to the `m`th.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_told(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        chain_of(old, c, now, new) == (chain, paths),
        gens_told(old.hist, a, old.slots[c].q),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        gens_told(old.hist, a + chain_acts(old, c, now, new).take(m), chain[m]),
    decreases m,
{
    let xs = chain_acts(old, c, now, new);
    if m == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        lemma_chain_told(old, c, now, new, chain, paths, a, m - 1);
        lemma_chain_dgram(old, c, now, new, chain, paths, m - 1);
        let n = old.hist.len() as int;
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m - 1));
        let b = a + xs.take(m - 1);
        lemma_sent(old.hist, b, chain[m - 1], now, chain[m], paths[m - 1], ev_data(new.hist[n + m - 1]), n + m - 1);
        assert(xs[m - 1] == (Act::Sent {
            at: n + m - 1,
            ps: last_dgram(chain[m]).packets,
            gens: gens_from(chain[m - 1], now, last_dgram(chain[m]).packets),
        }));
        assert(b.push(xs[m - 1]) =~= a + xs.take(m));
    }
}

/// Why they refused a packet, if they did.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_early(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        chain_of(old, c, now, new) == (chain, paths),
        early_told(old.hist, a, old.slots[c].q),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        early_told(old.hist, a + chain_acts(old, c, now, new).take(m), chain[m]),
    decreases m,
{
    let xs = chain_acts(old, c, now, new);
    if m == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        lemma_chain_early(old, c, now, new, chain, paths, a, m - 1);
        lemma_chain_dgram(old, c, now, new, chain, paths, m - 1);
        let n = old.hist.len() as int;
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m - 1));
        let b = a + xs.take(m - 1);
        lemma_early_sent(old.hist, b, chain[m - 1], now, chain[m], paths[m - 1], ev_data(new.hist[n + m - 1]), xs[m - 1]);
        assert(b.push(xs[m - 1]) =~= a + xs.take(m));
    }
}

/// The acts of a transmit unit.
pub open spec fn chain_acts(old: SpecServer, c: ConnId, now: u64, new: SpecServer) -> Seq<Act> {
    sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), unit_gens(old, c, now, new))
}

pub proof fn lemma_chain_is(old: SpecServer, c: ConnId, now: u64, new: SpecServer) -> (x: (Seq<SpecQuicServer>, Seq<PathId>))
    requires
        sent_ok(old, c, now, new),
    ensures
        x == chain_of(old, c, now, new),
        sends_chain(old, c, now, new, x.0, x.1),
{
    let (x, y) = choose|x: Seq<SpecQuicServer>, y: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, x, y);
    let z = (x, y);
    assert(sends_chain(old, c, now, new, z.0, z.1));
    chain_of(old, c, now, new)
}

/// A transmit unit.
proof fn lemma_unit_told(old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>)
    requires
        sent_ok(old, c, now, new),
        gens_told(old.hist, a, old.slots[c].q),
        early_told(old.hist, a, old.slots[c].q),
        old.hist.is_prefix_of(new.hist),
    ensures
        gens_told(new.hist, a + chain_acts(old, c, now, new), new.slots[c].q),
        early_told(new.hist, a + chain_acts(old, c, now, new), new.slots[c].q),
{
    let k = new.hist.len() - old.hist.len();
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_chain_told(old, c, now, new, chain, paths, a, k);
    lemma_chain_early(old, c, now, new, chain, paths, a, k);
    let xs = chain_acts(old, c, now, new);
    assert(xs.take(k) =~= xs);
    if chain[k + 1] != chain[k] {
        lemma_unsent_poll(old.hist, a + xs, chain[k], now, chain[k + 1], Seq::empty());
        lemma_early_unsent(old.hist, a + xs, chain[k], now, chain[k + 1], Seq::empty());
    }
    lemma_hist_on(old.hist, new.hist, a + xs, new.slots[c].q);
    lemma_early_hist(old.hist, new.hist, a + xs, new.slots[c].q);
}

/// A longer history.
proof fn lemma_hist_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        gens_told(h, a, q),
        h.is_prefix_of(h2),
    ensures
        gens_told(h2, a, q),
{
    reveal(gens_told);
    let s = kp_sum(q.kp);
    if begun_in(h, q.log, s.0) {
        quictls::api_spec::qs_held::lemma_ext_refl(q.log);
        lemma_begun_on(h, h2, q.log, q.log, s.0);
    }
}

/// B4 of each datagram of a transmit unit, over a history `h` that goes on from the unit's.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_led(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, c: ConnId, now: u64, new: SpecServer, l: Life, m: int)
    requires
        sent_ok(old, c, now, new),
        one_clock(h),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        slot_told(old.hist, cfg, l, old.slots[c].q),
        ticks_ok(old.hist, l),
        !over(l),
        all_came(old.hist, cfg, l),
        gens_told(old.hist, l.acts, old.slots[c].q),
        0 <= m < new.hist.len() - old.hist.len(),
    ensures
        ({
            let xs = chain_acts(old, c, now, new);
            gens_led(h, cfg, l, l.acts + xs.take(m), xs[m]->Sent_ps, xs[m]->Sent_gens)
        }),
{
    hide(gens_led);
    let n = old.hist.len() as int;
    let xs = chain_acts(old, c, now, new);
    let a = l.acts + xs.take(m);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_chain_told(old, c, now, new, chain, paths, l.acts, m);
    lemma_chain_dgram(old, c, now, new, chain, paths, m);
    assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m));
    assert(new.hist[n + m] == h.take(new.hist.len() as int)[n + m]);
    assert(old.hist.is_prefix_of(h)) by {
        assert(old.hist =~= h.take(n)) by {
            assert forall|i: int| 0 <= i < n implies old.hist[i] == h[i] by {
                assert(old.hist[i] == new.hist.take(n)[i]);
                assert(new.hist[i] == h.take(new.hist.len() as int)[i]);
            }
        }
    }
    assert(l.acts =~= a.take(l.acts.len() as int));
    lemma_told_idle(old.hist, h, cfg.chains, l, Life { acts: a, ..l }, old.slots[c].q.log);
    assert forall|at: int| 0 <= at < old.hist.len() && (#[trigger] h[at]) is Recv implies ev_now(h[at]) <= time_of(h, a) by {
        lemma_came_by(old.hist, h, cfg, l, a, at);
    }
    lemma_dgram_led(old.hist, h, cfg, l, a, chain[m], now, chain[m + 1], paths[m], ev_data(h[n + m]));
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// One unit that sends nothing, for one slot after it.
#[verifier::spinoff_prover]
proof fn lemma_quiet_slot(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        sends_told(old, w),
        sends_told(new, w2),
        slots_led(old, w),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        logs_same(old, new),
        !(u is Transmit),
        w2.who.contains_key(c),
        w2.who == acts_next(old, u, new, w).who && w2.owner == acts_next(old, u, new, w).owner,
        crate::phases::slots_installed(new),
    ensures
        gens_told(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q),
        early_told(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q),
        worn_told(new.hist, w2.owner, w2.who[c], w2.ls[w2.who[c]].acts, new.slots[c].q),
{
    let j = w2.who[c];
    assert(new.slots.dom().contains(c));
    let (m, q) = (w2.ls[j], new.slots[c].q);
    assert(crate::phases::kp_rested(q));
    assert(slot_told(new.hist, new.cfg, m, q)) by {
        reveal(heard_ok);
    }
    crate::recs::lemma_unsent(old, new, w, w2, j);
    assert(sents(m.acts) == sent_log(q));
    if w.who.contains_key(c) {
        assert(old.slots.dom().contains(c));
        let (l, p) = (w.ls[j], old.slots[c].q);
        assert(stash_told(old.hist, w.owner, w.who[c], old.slots[c])) by {
            reveal(heard_ok);
        }
        assert(gens_told(old.hist, l.acts, p)) by {
            reveal(slots_led);
        }
        let d = lemma_slot_went(old, u, new, c, w);
        lemma_quiet(old.hist, new.hist, new.cfg, l, m, p, q, d);
        assert(early_told(old.hist, l.acts, p)) by {
            reveal(slots_led);
        }
        assert(kp_installed(p) && shaped(l.acts) && (unforgot(p) ==> gen_sent(l.acts) <= kp_sum(p.kp).0)) by {
            reveal(gens_told);
        }
        lemma_early_quiet(old.hist, new.hist, new.cfg, l, m, p, q, d);
        assert(worn_told(old.hist, w.owner, w.who[c], l.acts, p)) by {
            reveal(slots_led);
        }
        lemma_worn_unit(old, u, new, c, w, m.acts);
    } else {
        assert(!old.slots.contains_key(c)) by {
            assert(!w.who.dom().contains(c));
        }
        assert(j >= w.ls.len()) by {
            assert(begun_as(old, m));
            if j < w.ls.len() {
                lemma_not_begun(old, w, w2, j);
            }
        }
        lemma_born_led(old, u, new, new.cfg, c, m);
        lemma_worn_begun(old, u, new, c, w, w2);
    }
}

/// A life there was did not begin in the step.
proof fn lemma_not_begun(old: SpecServer, w: World, w2: World, j: int)
    requires
        world_ok(old, w),
        grows(w.ls, w2.ls),
        0 <= j < w.ls.len(),
    ensures
        !begun_as(old, w2.ls[j]),
{
    let (l, m) = (w.ls[j], w2.ls[j]);
    assert(life_grows(l, m));
    assert(ticks_ok(old.hist, l));
    assert(m.acts.take(l.acts.len() as int)[0] == m.acts[0]);
}

/// A transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_sent_slots(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, w: World, w2: World)
    requires
        sent_ok(old, slot, now, new),
        old.hist.is_prefix_of(new.hist),
        world_ok(old, w),
        slots_led(old, w),
        w2.who == w.who,
        w.owner.submap_of(w2.owner),
        w2.ls.len() == w.ls.len(),
        w.who.contains_key(slot),
        forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w2.ls[j]).acts == if j == w.who[slot] {
            w.ls[j].acts + chain_acts(old, slot, now, new)
        } else {
            w.ls[j].acts
        },
    ensures
        slots_led(new, w2),
{
    reveal(slots_led);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies gens_told(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q) && early_told(new.hist,
        w2.ls[w2.who[c]].acts, new.slots[c].q) && worn_told(new.hist, w2.owner, w2.who[c], w2.ls[w2.who[c]].acts, new.slots[c].q) by {
        assert(w.who.contains_key(c));
        assert(gens_told(old.hist, w.ls[w.who[c]].acts, old.slots[c].q));
        if c == slot {
            lemma_unit_told(old, c, now, new, w.ls[w.who[c]].acts);
            lemma_worn_transmit(old, c, now, new, w.owner, w2.owner, w.who[c], w.ls[w.who[c]].acts);
        } else {
            assert(old.slots.dom().contains(c));
            assert(new.slots[c] == old.slots[c]);
            lemma_hist_on(old.hist, new.hist, w.ls[w.who[c]].acts, old.slots[c].q);
            lemma_early_hist(old.hist, new.hist, w.ls[w.who[c]].acts, old.slots[c].q);
            lemma_worn_later(old.hist, new.hist, w.owner, w2.owner, w.who[c], w.ls[w.who[c]].acts, old.slots[c].q);
        }
    }
}

/// At every view of a run.
pub proof fn lemma_slots_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        slots_led(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_slots_upto(h, cfg, run, units, k - 1);
        lemma_slots_next(h, cfg, run, units, k - 1);
    } else {
        reveal(slots_led);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_slots_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        slots_led(run[i], led_of(run, units, i).0),
    ensures
        slots_led(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_led_step(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i);
    lemma_wrote_upto(h, cfg, run, units, i + 1);
    assert(sends_told(old, w) && sends_told(new, w2)) by {
        reveal(led_at);
    }
    if let Unit::Transmit { slot, now } = u {
        assert(sent_ok(old, slot, now, new));
        assert(w.who.contains_key(slot)) by {
            assert(old.slots.dom().contains(slot));
            assert(w.who.dom().contains(slot));
        }
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, w);
        reveal(moved_next);
        crate::amps::lemma_owner_on(old, u, new, w);
        lemma_sent_slots(old, slot, now, new, w, w2);
    } else {
        assert(w2.who == acts_next(old, u, new, w).who && w2.owner == acts_next(old, u, new, w).owner) by {
            reveal(led_next);
        }
        reveal(slots_led);
        assert(crate::phases::slots_installed(new)) by {
            assert(run.len() == units.len() + 1 && crate::phases::keys_ok(run)) by {
                reveal(server_ok_run);
            }
            crate::phases::lemma_rested_at(run, i + 1);
        }
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies gens_told(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q) && early_told(
            new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q) && worn_told(new.hist, w2.owner, w2.who[c], w2.ls[w2.who[c]].acts, new.slots[c].q) by {
            if old.slots.contains_key(c) {
                assert(new.slots.dom().contains(c));
            }
            lemma_quiet_slot(old, u, new, w, w2, c);
        }
    }
}

} // verus!
