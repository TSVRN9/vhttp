//! Why a connection closed with KEY_UPDATE_ERROR (RFC 9001 §6.2, §6.4), by induction over the run beside `gens.rs`: the client updated its
//! keys twice before we acknowledged the first (`master::update_early`), or two of its packets came with the higher number under the older
//! keys (`master::keys_crossed`). quictls says what a step's log and key phase have (`updates::kp_went`, `updates::tx_early`); here it is
//! kept over a life in the log's terms (`early_told`), and read off the acts when the close goes out (`lemma_early_unit`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gens::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::sealed::*;
use crate::wrote::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use quic::ack::{ack_contains, ack_range, spec_ack_smallest, SpecAck};
use quic::api_spec::p4d::{acks_from, SpecKeyPhase};
use quic::codes::KEY_UPDATE_ERROR;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_gen::*;
use quictls::api_spec::qs_held::{installed, log_ext};
use quictls::api_spec::qs_rest::{all_in, app_got};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::qsg::recs::last_dgram;
use quictls::updates::*;
use quictls::why_known::refused_in;
use tls::flight::Level;

verus! {

// =====================================================================================================================
// The invariant
// =====================================================================================================================

/// The packet `pn` under the keys of generation `g` came.
pub open spec fn came_in(h: Seq<Ev>, log: Seq<TlsCall>, g: nat, pn: u64) -> bool {
    exists|at: int| 0 <= at < h.len() && (#[trigger] h[at]) is Recv && came_as(log, ev_data(h[at]), g, pn)
}

/// The reason to refuse the packet `pn` of generation `g`, which came in `h[at]`: `update_early` or `keys_crossed`, by the log.
pub open spec fn too_soon(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, at: int, g: nat, pn: u64) -> bool {
    ||| g > 1 && begun_in(h, log, (g - 1) as nat) && !acked_before(a, (g - 1) as nat, at)
    ||| exists|f: nat, n: u64| #[trigger] came_in(h, log, f, n) && f < g && n > pn
}

pub open spec fn early_at(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, at: int, g: nat, pn: u64) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv && came_as(log, ev_data(h[at]), g, pn)
    &&& too_soon(h, a, log, at, g, pn)
}

/// A packet came that was to be refused.
pub open spec fn early_in(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>) -> bool {
    exists|at: int, g: nat, pn: u64| #[trigger] early_at(h, a, log, at, g, pn)
}

/// The 1-RTT packets that `a` opened are in the key phase's record.
pub open spec fn opened_rx(a: Seq<Act>, kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(k) ==> forall|r: int| 0 <= r < a.len() ==> ((#[trigger] a[r]) matches Act::Opened { gen, p, .. } ==> p.kind is OneRtt ==> k.rx.contains(
        (p.pn, gen)))
}

/// An update of the client's that waits for our acknowledgment has none.
pub open spec fn waits(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, s: (nat, Option<u64>, bool)) -> bool {
    s.2 ==> s.0 > 0 && begun_in(h, log, s.0) && !update_acked(a, s.0)
}

pub open spec fn all_rx_came(h: Seq<Ev>, log: Seq<TlsCall>, rx: Seq<(u64, nat)>) -> bool {
    forall|z: (u64, nat)| #[trigger] rx.contains(z) ==> came_in(h, log, z.1, z.0)
}

/// The key phase of the connection `q`, whose life did `a`, and why it refused a packet if it did with KEY_UPDATE_ERROR.
#[verifier::opaque]
pub open spec fn early_told(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& kp_low(q.kp)
    &&& opened_rx(a, q.kp)
    &&& waits(h, a, q.log, kp_sum(q.kp))
    &&& all_rx_came(h, q.log, kp_rx(q.kp))
    &&& refused_in(q.log, KEY_UPDATE_ERROR) ==> early_in(h, a, q.log)
}

// =====================================================================================================================
// A longer history, log and life
// =====================================================================================================================

proof fn lemma_came_on(h: Seq<Ev>, h2: Seq<Ev>, x: Seq<TlsCall>, y: Seq<TlsCall>, g: nat, pn: u64)
    requires
        came_in(h, x, g, pn),
        h.is_prefix_of(h2),
        log_ext(x, y),
    ensures
        came_in(h2, y, g, pn),
{
    let at = choose|at: int| 0 <= at < h.len() && (#[trigger] h[at]) is Recv && came_as(x, ev_data(h[at]), g, pn);
    assert(h2[at] == h[at]);
    lemma_came_ext(x, y, ev_data(h[at]), g, pn);
}

/// No acknowledgment sent before `h[at]` is in the longer life either, if it sent nothing new before that.
#[verifier::spinoff_prover]
proof fn lemma_unacked_on(a: Seq<Act>, b: Seq<Act>, n: nat, at: int)
    requires
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Sent { at: x, .. } ==> x >= at),
        !acked_before(a, n, at),
    ensures
        !acked_before(b, n, at),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == #[trigger] b[i] by {}
    if acked_before(b, n, at) {
        let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger b[i]->Sent_ps[j].frames[m], b[r]->Opened_p]
            0 <= i < b.len() && b[i] is Sent && b[i]->Sent_at < at && 0 <= j < b[i]->Sent_ps.len() && b[i]->Sent_ps[j].kind is OneRtt
                && b[i]->Sent_gens[j] == n && 0 <= m < b[i]->Sent_ps[j].frames.len() && 0 <= r < i && b[r] is Opened && b[r]->Opened_p.kind is OneRtt
                && b[r]->Opened_gen == n && (b[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, b[r]->Opened_p.pn));
        assert(i < a.len());
        assert(a[i] == b[i] && a[r] == b[r]);
        assert(a[i]->Sent_ps[j].frames[m] == b[i]->Sent_ps[j].frames[m] && a[r]->Opened_p == b[r]->Opened_p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_early_on(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Seq<TlsCall>, y: Seq<TlsCall>)
    requires
        early_in(h, a, x),
        h.is_prefix_of(h2),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Sent { at, .. } ==> at >= h.len()),
        log_ext(x, y),
    ensures
        early_in(h2, b, y),
{
    let (at, g, pn) = choose|at: int, g: nat, pn: u64| #[trigger] early_at(h, a, x, at, g, pn);
    assert(h2[at] == h[at]);
    lemma_came_ext(x, y, ev_data(h[at]), g, pn);
    if g > 1 && begun_in(h, x, (g - 1) as nat) && !acked_before(a, (g - 1) as nat, at) {
        lemma_begun_on(h, h2, x, y, (g - 1) as nat);
        lemma_unacked_on(a, b, (g - 1) as nat, at);
    } else {
        let (f, n) = choose|f: nat, n: u64| #[trigger] came_in(h, x, f, n) && f < g && n > pn;
        lemma_came_on(h, h2, x, y, f, n);
    }
    assert(early_at(h2, b, y, at, g, pn));
}

/// What was not acknowledged was not before `h[at]`.
proof fn lemma_never_before(a: Seq<Act>, n: nat, at: int)
    requires
        !update_acked(a, n),
    ensures
        !acked_before(a, n, at),
{
    if acked_before(a, n, at) {
        let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger a[i]->Sent_ps[j].frames[m], a[r]->Opened_p]
            0 <= i < a.len() && a[i] is Sent && a[i]->Sent_at < at && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt
                && a[i]->Sent_gens[j] == n && 0 <= m < a[i]->Sent_ps[j].frames.len() && 0 <= r < i && a[r] is Opened && a[r]->Opened_p.kind is OneRtt
                && a[r]->Opened_gen == n && (a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn));
        assert(a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn));
    }
}

/// Acts that send nothing acknowledge nothing.
#[verifier::spinoff_prover]
proof fn lemma_waits_on(a: Seq<Act>, b: Seq<Act>, n: nat)
    requires
        crate::recs::unsent(a, b),
        !update_acked(a, n),
    ensures
        !update_acked(b, n),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == #[trigger] b[i] by {
        assert(b.take(a.len() as int)[i] == b[i]);
    }
    if update_acked(b, n) {
        let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger b[i]->Sent_ps[j].frames[m], b[r]->Opened_p]
            0 <= i < b.len() && b[i] is Sent && 0 <= j < b[i]->Sent_ps.len() && b[i]->Sent_ps[j].kind is OneRtt && b[i]->Sent_gens[j] == n
                && 0 <= m < b[i]->Sent_ps[j].frames.len() && 0 <= r < i && b[r] is Opened && b[r]->Opened_p.kind is OneRtt
                && b[r]->Opened_gen == n && (b[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, b[r]->Opened_p.pn));
        assert(i < a.len());
        assert(a[i] == b[i] && a[r] == b[r]);
        assert(a[i]->Sent_ps[j].frames[m] == b[i]->Sent_ps[j].frames[m] && a[r]->Opened_p == b[r]->Opened_p);
    }
}

/// Nothing is acknowledged under keys that nothing was sent with.
#[verifier::spinoff_prover]
proof fn lemma_unused(a: Seq<Act>, n: nat)
    requires
        shaped(a),
        gen_sent(a) < n,
    ensures
        !update_acked(a, n),
{
    if update_acked(a, n) {
        let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger a[i]->Sent_ps[j].frames[m], a[r]->Opened_p]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[i]->Sent_gens[j] == n
                && 0 <= m < a[i]->Sent_ps[j].frames.len() && 0 <= r < i && a[r] is Opened && a[r]->Opened_p.kind is OneRtt
                && a[r]->Opened_gen == n && (a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn));
        assert(shape_ok(a[i]->Sent_ps, a[i]->Sent_gens));
        assert(j == a[i]->Sent_ps.len() - 1);
        lemma_gen_least(a, i);
    }
}

proof fn lemma_gen_least(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        a[i] matches Act::Sent { ps, gens, .. } && ps.len() > 0 && gens.len() == ps.len() && ps.last().kind is OneRtt,
    ensures
        a[i]->Sent_gens.last() <= gen_sent(a),
    decreases a.len(),
{
    if i < a.len() - 1 {
        assert(a.drop_last()[i] == a[i]);
        lemma_gen_least(a.drop_last(), i);
    }
}

// =====================================================================================================================
// The steps of a connection
// =====================================================================================================================

/// What the acts opened is in the record, as the log's packets are.
#[verifier::spinoff_prover]
proof fn lemma_opened_rx(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, m, q.log),
        all_in(q.kp, q.log),
    ensures
        opened_rx(m.acts, q.kp),
{
    if let Some(k) = q.kp {
        let (a, x) = (m.acts, raw(h, m.acts));
        assert(norm(x) == norm(q.log)) by {
            reveal(told_by);
        }
        reveal(all_in);
        assert forall|r: int| 0 <= r < a.len() implies ((#[trigger] a[r]) matches Act::Opened { gen, p, .. } ==> p.kind is OneRtt ==> k.rx.contains(
            (p.pn, gen))) by {
            if a[r] is Opened {
                assert(x[r] == raw1(h, a[r]));
                let i = lemma_twin(x, q.log, r);
                assert(app_got(q.log[i]) == app_got(x[r]));
            }
        }
    }
}

/// The datagram that a step was given.
pub open spec fn given(h: Seq<Ev>, d: Option<Seq<u8>>) -> bool {
    d matches Some(x) ==> exists|at: int| 0 <= at < h.len() && (#[trigger] h[at]) is Recv && ev_data(h[at]) == x
}

/// The record after a step but `transmit`.
#[verifier::spinoff_prover]
proof fn lemma_rx_quiet(h: Seq<Ev>, h2: Seq<Ev>, p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        all_rx_came(h, p.log, kp_rx(p.kp)),
        h.is_prefix_of(h2),
        kp_went(p.kp, p.log, q.kp, q.log, d),
        given(h2, d),
    ensures
        all_rx_came(h2, q.log, kp_rx(q.kp)),
{
    reveal(kp_went);
    assert forall|z: (u64, nat)| #[trigger] kp_rx(q.kp).contains(z) implies came_in(h2, q.log, z.1, z.0) by {
        assert(came_by(kp_rx(p.kp), q.log, d, z));
        lemma_by_came(h, h2, p, q, d, z);
    }
}

proof fn lemma_by_came(h: Seq<Ev>, h2: Seq<Ev>, p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>, z: (u64, nat))
    requires
        all_rx_came(h, p.log, kp_rx(p.kp)),
        h.is_prefix_of(h2),
        log_ext(p.log, q.log),
        given(h2, d),
        came_by(kp_rx(p.kp), q.log, d, z),
    ensures
        came_in(h2, q.log, z.1, z.0),
{
    if kp_rx(p.kp).contains(z) {
        lemma_came_on(h, h2, p.log, q.log, z.1, z.0);
    } else {
        let at = choose|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv && ev_data(h2[at]) == d->Some_0;
        assert(came_as(q.log, ev_data(h2[at]), z.1, z.0));
    }
}

/// A packet that the step refused with KEY_UPDATE_ERROR.
#[verifier::spinoff_prover]
proof fn lemma_new_refused(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>, i: int)
    requires
        early_told(h, l.acts, p),
        shaped(l.acts),
        gen_sent(l.acts) <= kp_sum(p.kp).0,
        h.is_prefix_of(h2),
        crate::recs::unsent(l.acts, m.acts),
        kp_went(p.kp, p.log, q.kp, q.log, d),
        given(h2, d),
        told_by(h2, cfg.chains, m, q.log),
        p.log.len() <= i < q.log.len(),
        q.log[i] matches TlsCall::Bad { code, .. } && code == KEY_UPDATE_ERROR,
    ensures
        early_in(h2, m.acts, q.log),
{
    reveal(early_told);
    reveal(kp_went);
    let (a, b, log) = (l.acts, m.acts, q.log);
    assert(early_went(p.kp, p.log, log, d, log[i]));
    let (g, pn) = (log[i]->Bad_gen, log[i]->Bad_p.pn);
    let at = choose|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv && ev_data(h2[at]) == d->Some_0;
    assert(came_as(log, ev_data(h2[at]), g, pn)) by {
        reveal(told_by);
        lemma_bad_came(cfg.chains, m.tp, log, i);
    }
    let s = kp_sum(p.kp);
    if s.2 && g == s.0 + 1 {
        lemma_begun_on(h, h2, p.log, log, s.0);
        lemma_waits_on(a, b, s.0);
        lemma_never_before(b, s.0, at);
    } else if exists|z: (u64, nat)| #[trigger] came_by(kp_rx(p.kp), log, d, z) && z.1 < g && z.0 > pn {
        let z = choose|z: (u64, nat)| #[trigger] came_by(kp_rx(p.kp), log, d, z) && z.1 < g && z.0 > pn;
        lemma_by_came(h, h2, p, q, d, z);
    } else {
        let n = (g - 1) as nat;
        assert(began(log, ev_data(h2[at]), n));
        lemma_unused(a, n);
        lemma_waits_on(a, b, n);
        lemma_never_before(b, n, at);
    }
    assert(too_soon(h2, b, log, at, g, pn));
    assert(early_at(h2, b, log, at, g, pn));
}

/// Every step but `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_early_quiet(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, p: SpecQuicServer, q: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        early_told(h, l.acts, p),
        shaped(l.acts),
        gen_sent(l.acts) <= kp_sum(p.kp).0 || p.kp is None && installed(p.log, Level::OneRtt),
        h.is_prefix_of(h2),
        crate::recs::unsent(l.acts, m.acts),
        kp_went(p.kp, p.log, q.kp, q.log, d),
        given(h2, d),
        told_by(h2, cfg.chains, m, q.log),
        all_in(q.kp, q.log),
    ensures
        early_told(h2, m.acts, q),
{
    let (a, b) = (l.acts, m.acts);
    let (s, t) = (kp_sum(p.kp), kp_sum(q.kp));
    lemma_opened_rx(h2, cfg, m, q);
    assert(all_rx_came(h, p.log, kp_rx(p.kp)) && waits(h, a, p.log, s) && kp_low(p.kp)) by {
        reveal(early_told);
    }
    lemma_rx_quiet(h, h2, p, q, d);
    assert(log_ext(p.log, q.log) && kp_low(q.kp)) by {
        reveal(kp_went);
    }
    assert(waits(h2, b, q.log, t)) by {
        if t.2 {
            reveal(kp_went);
            if s == t {
                lemma_begun_on(h, h2, p.log, q.log, s.0);
                lemma_waits_on(a, b, s.0);
            } else {
                let at = choose|at: int| 0 <= at < h2.len() && (#[trigger] h2[at]) is Recv && ev_data(h2[at]) == d->Some_0;
                assert(began(q.log, ev_data(h2[at]), t.0));
                lemma_unused(a, t.0);
                lemma_waits_on(a, b, t.0);
            }
        }
    }
    assert(refused_in(q.log, KEY_UPDATE_ERROR) ==> early_in(h2, b, q.log)) by {
        if refused_in(q.log, KEY_UPDATE_ERROR) {
            let i = choose|i: int| 0 <= i < q.log.len() && (#[trigger] q.log[i] matches TlsCall::Bad { code: x, .. } && x == KEY_UPDATE_ERROR);
            if i < p.log.len() {
                assert(p.log[i] == q.log[i]) by {
                    reveal(log_ext);
                }
                assert(early_in(h, a, p.log)) by {
                    reveal(early_told);
                }
                assert(a.is_prefix_of(b));
                lemma_early_on(h, h2, a, b, p.log, q.log);
            } else {
                assert(early_went(p.kp, p.log, q.log, d, q.log[i])) by {
                    reveal(kp_went);
                }
                lemma_new_refused(h, h2, cfg, l, m, p, q, d, i);
            }
        }
    }
    reveal(early_told);
}

/// A life just begun.
#[verifier::spinoff_prover]
pub proof fn lemma_early_born(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, m, q.log),
        all_in(q.kp, q.log),
        kp_low(q.kp),
        !kp_sum(q.kp).2,
        kp_rx(q.kp) == Seq::<(u64, nat)>::empty(),
        none_early(q.log),
    ensures
        early_told(h, m.acts, q),
{
    reveal(early_told);
    lemma_opened_rx(h, cfg, m, q);
}

/// No range of an ACK frame goes above its largest number.
proof fn lemma_smallest_low(s0: int, r: Seq<(u64, u64)>)
    ensures
        spec_ack_smallest(s0, r) <= s0,
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_smallest_low(s0, r.drop_last());
    }
}

proof fn lemma_ack_top(x: SpecAck, pn: u64)
    requires
        ack_contains(x, pn),
    ensures
        pn <= x.largest,
{
    let i = choose|i: int| -1 <= i < x.ranges.len() && (#[trigger] ack_range(x, i)).0 <= pn <= ack_range(x, i).1;
    if i >= 0 {
        lemma_smallest_low(x.largest - x.first_range, x.ranges.take(i));
    }
}

/// The datagram `x` acknowledges no packet of the client's update, if quictls says that the update still waits.
#[verifier::spinoff_prover]
proof fn lemma_waits_sent(a: Seq<Act>, x: Act, p: SpecQuicServer, q: SpecQuicServer)
    requires
        x is Sent,
        tx_early(p.kp, q.kp, Some(x->Sent_ps)),
        kp_low(p.kp),
        opened_rx(a, p.kp),
        kp_sum(q.kp).2,
        !update_acked(a, kp_sum(p.kp).0),
    ensures
        !update_acked(a.push(x), kp_sum(q.kp).0),
{
    hide(ack_contains);
    let (b, n) = (a.push(x), kp_sum(q.kp).0);
    let k = p.kp->Some_0;
    let f0 = k.first_rx->Some_0;
    assert forall|i: int| 0 <= i < a.len() implies a[i] == #[trigger] b[i] by {}
    if update_acked(b, n) {
        let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger b[i]->Sent_ps[j].frames[m], b[r]->Opened_p]
            0 <= i < b.len() && b[i] is Sent && 0 <= j < b[i]->Sent_ps.len() && b[i]->Sent_ps[j].kind is OneRtt && b[i]->Sent_gens[j] == n
                && 0 <= m < b[i]->Sent_ps[j].frames.len() && 0 <= r < i && b[r] is Opened && b[r]->Opened_p.kind is OneRtt
                && b[r]->Opened_gen == n && (b[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, b[r]->Opened_p.pn));
        assert(a[r] == b[r]);
        if i < a.len() {
            assert(a[i] == b[i]);
            assert(a[i]->Sent_ps[j].frames[m] == b[i]->Sent_ps[j].frames[m] && a[r]->Opened_p == b[r]->Opened_p);
        } else {
            let y = x->Sent_ps[j];
            let pn = a[r]->Opened_p.pn;
            assert(k.rx.contains((pn, n)));
            assert(f0 <= pn);
            lemma_ack_top(y.frames[m]->Ack_0, pn);
            assert(acks_from(y.frames, f0));
            assert(none_from(x->Sent_ps, f0));
        }
    }
}

/// A transmit that sent the datagram `x`, after all of `h`.
#[verifier::spinoff_prover]
pub proof fn lemma_early_sent(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, x: Act)
    requires
        early_told(h, a, p),
        transmit_step(p, now, q, Some(path), out),
        x matches Act::Sent { at, ps, .. } && at >= h.len() && ps == last_dgram(q).packets,
    ensures
        early_told(h, a.push(x), q),
{
    let b = a.push(x);
    lemma_transmit_went(p, now, q, Some(path), out);
    lemma_transmit_early(p, now, q, Some(path), out);
    reveal(early_told);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == #[trigger] b[i] by {}
    assert(opened_rx(b, q.kp));
    assert(waits(h, b, q.log, kp_sum(q.kp))) by {
        if kp_sum(q.kp).2 {
            lemma_waits_sent(a, x, p, q);
        }
    }
    if refused_in(q.log, KEY_UPDATE_ERROR) {
        quictls::api_spec::qs_held::lemma_ext_refl(p.log);
        assert(a.is_prefix_of(b));
        lemma_early_on(h, h, a, b, p.log, q.log);
    }
}

/// The transmit that gave none.
#[verifier::spinoff_prover]
pub proof fn lemma_early_unsent(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, out: Seq<u8>)
    requires
        early_told(h, a, p),
        transmit_step(p, now, q, None, out),
    ensures
        early_told(h, a, q),
{
    lemma_transmit_went(p, now, q, None, out);
    lemma_transmit_early(p, now, q, None, out);
    reveal(early_told);
}

/// A longer history.
#[verifier::spinoff_prover]
pub proof fn lemma_early_hist(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        early_told(h, a, q),
        h.is_prefix_of(h2),
    ensures
        early_told(h2, a, q),
{
    reveal(early_told);
    quictls::api_spec::qs_held::lemma_ext_refl(q.log);
    if kp_sum(q.kp).2 {
        lemma_begun_on(h, h2, q.log, q.log, kp_sum(q.kp).0);
    }
    assert forall|z: (u64, nat)| #[trigger] kp_rx(q.kp).contains(z) implies came_in(h2, q.log, z.1, z.0) by {
        lemma_came_on(h, h2, q.log, q.log, z.1, z.0);
    }
    if refused_in(q.log, KEY_UPDATE_ERROR) {
        lemma_early_on(h, h2, a, a, q.log, q.log);
    }
}

// =====================================================================================================================
// By the acts
// =====================================================================================================================

/// A packet that came, as the connection's log has it, came by the acts.
#[verifier::spinoff_prover]
proof fn lemma_came_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, at: int, g: nat, pn: u64)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, log),
        0 <= at < h.len() && h[at] is Recv,
        ev_now(h[at]) <= time_of(h, a),
        came_as(log, ev_data(h[at]), g, pn),
    ensures
        came_under(h, cfg, l, a, at, g, pn),
{
    hide(unprotected);
    let (d, k, x) = (ev_data(h[at]), PacketKind::OneRtt, raw(h, a));
    reveal(told_by);
    reveal(came_as);
    let (off, t, key) = choose|off: nat, t: nat, key: quic::aead::SpecKeyPair| #[trigger] came_at(log, d, g, pn, off, t, key);
    let y0 = log.take(t as int);
    lemma_count_mono(log, t as int, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    lemma_norm_len(x);
    lemma_norm_len(log);
    let s = lemma_count_reach(x, count(y0));
    lemma_same_seen(x, log, s, t as int);
    lemma_raw_take(h, a, s);
    lemma_packet_at(d, off);
    assert(log.len() > 0) by {
        reveal(acts_ok);
    }
    lemma_keys(h, cfg, l, a, log, log.len() as int, k, g, key);
    lemma_largest_raw(h, a.take(s), k);
    lemma_got_same(raw(h, a.take(s)), y0, k);
    lemma_unprotect_same(h, cfg, l, a, d, off, k, g, largest_got(y0, k), key);
    assert(came_there(h, cfg, l, a, at, off, s as nat, g, pn));
}

/// The reason in the log is one in the acts.
#[verifier::spinoff_prover]
pub proof fn lemma_early_acts(h0: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>)
    requires
        early_in(h0, a, log),
        h0.is_prefix_of(h),
        forall|at: int| 0 <= at < h0.len() && (#[trigger] h[at]) is Recv ==> ev_now(h[at]) <= time_of(h, a),
        told_by(h, cfg.chains, Life { acts: a, ..l }, log),
    ensures
        update_early(h, cfg, l, a) || keys_crossed(h, cfg, l, a),
{
    hide(authentic);
    hide(came_under);
    let (at, g, pn) = choose|at: int, g: nat, pn: u64| #[trigger] early_at(h0, a, log, at, g, pn);
    assert(h[at] == h0[at]);
    lemma_came_acts(h, cfg, l, a, log, at, g, pn);
    if g > 1 && begun_in(h0, log, (g - 1) as nat) && !acked_before(a, (g - 1) as nat, at) {
        let x = choose|x: int| 0 <= x < h0.len() && (#[trigger] h0[x]) is Recv && began(log, ev_data(h0[x]), (g - 1) as nat);
        assert(h[x] == h0[x]);
        lemma_began(h, cfg, l, a, log, x, (g - 1) as nat);
    } else {
        let (f, n) = choose|f: nat, n: u64| #[trigger] came_in(h0, log, f, n) && f < g && n > pn;
        let x = choose|x: int| 0 <= x < h0.len() && (#[trigger] h0[x]) is Recv && came_as(log, ev_data(h0[x]), f, n);
        assert(h[x] == h0[x]);
        lemma_came_acts(h, cfg, l, a, log, x, f, n);
    }
}

/// A transmit unit: why the connection had refused a packet with KEY_UPDATE_ERROR, by the acts before the `m`th datagram, over a history `h`
/// that goes on from the unit's.
#[verifier::spinoff_prover]
pub proof fn lemma_early_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, c: quic::route::ConnId, now: u64, new: SpecServer, l: Life, m: int)
    requires
        sent_ok(old, c, now, new),
        one_clock(h),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        slot_told(old.hist, cfg, l, old.slots[c].q),
        ticks_ok(old.hist, l),
        !crate::lives::over(l),
        crate::came::all_came(old.hist, cfg, l),
        early_told(old.hist, l.acts, old.slots[c].q),
        0 <= m <= new.hist.len() - old.hist.len(),
        refused_in(old.slots[c].q.log, KEY_UPDATE_ERROR),
    ensures
        ({
            let a = l.acts + chain_acts(old, c, now, new).take(m);
            update_early(h, cfg, l, a) || keys_crossed(h, cfg, l, a)
        }),
{
    let n = old.hist.len() as int;
    let xs = chain_acts(old, c, now, new);
    let a = l.acts + xs.take(m);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_chain_early(old, c, now, new, chain, paths, l.acts, m);
    lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, new.hist.len() - n, m);
    assert(old.hist.is_prefix_of(h)) by {
        assert(old.hist =~= h.take(n)) by {
            assert forall|i: int| 0 <= i < n implies old.hist[i] == h[i] by {
                assert(old.hist[i] == new.hist.take(n)[i]);
                assert(new.hist[i] == h.take(new.hist.len() as int)[i]);
            }
        }
    }
    assert(l.acts =~= a.take(l.acts.len() as int));
    crate::heard_step::lemma_told_idle(old.hist, h, cfg.chains, l, Life { acts: a, ..l }, old.slots[c].q.log);
    assert forall|at: int| 0 <= at < old.hist.len() && (#[trigger] h[at]) is Recv implies ev_now(h[at]) <= time_of(h, a) by {
        lemma_came_by(old.hist, h, cfg, l, a, at);
    }
    assert(early_in(old.hist, a, old.slots[c].q.log)) by {
        reveal(early_told);
    }
    lemma_early_acts(old.hist, h, cfg, l, a, old.slots[c].q.log);
}

} // verus!
