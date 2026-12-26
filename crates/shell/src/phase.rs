//! RFC 9001 §6.1 over a life's acts: which packets the acknowledgment that a key update of ours waits for is of (`gens.rs`). Every 1-RTT
//! packet sent under a number no less than the first of the key phase held is of that phase (`in_phase`), as numbers only rise; so the
//! packet that quictls has acknowledged (`acked_since`) is one, and the frame that acknowledges it is among those the acts opened.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use quic::conn::{log_pns, packets_pns};
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quictls::api_spec::qs_sealed::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::updates::*;

verus! {

/// Every 1-RTT packet of `a` with a number no less than `f` was sent in the generation `g`.
pub open spec fn one_phase(a: Seq<Act>, f: u64, g: nat) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { ps, gens, .. } ==> ps.last().kind is OneRtt && ps.last().pn >= f
        ==> gens.last() == g)
}

/// And every one sent in the generation `g` has a number no less than `f`; without `f` there is none.
pub open spec fn from_first(a: Seq<Act>, f: Option<u64>, g: nat) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { ps, gens, .. } ==> (ps.last().kind is OneRtt && gens.last() == g
        ==> (f matches Some(n) && n <= ps.last().pn)))
}

/// So of the key phase `s` (`kp_sum`): its first packet, once one was sent in it, divides those of the phase from the ones before.
pub open spec fn in_phase(a: Seq<Act>, s: (nat, Option<u64>, bool)) -> bool {
    (s.1 matches Some(f) ==> one_phase(a, f, s.0)) && from_first(a, s.1, s.0)
}

/// Acts that send nothing.
pub proof fn lemma_from_on(a: Seq<Act>, b: Seq<Act>, f: Option<u64>, g: nat)
    requires
        from_first(a, f, g),
        crate::recs::unsent(a, b),
    ensures
        from_first(b, f, g),
{
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> (ps.last().kind is OneRtt
        && gens.last() == g ==> (f matches Some(n) && n <= ps.last().pn))) by {
        if i < a.len() {
            assert(b.take(a.len() as int)[i] == b[i]);
            assert(a[i] == b[i]);
        }
    }
}

/// None was sent in a generation newer than those sent in.
pub proof fn lemma_from_none(a: Seq<Act>, g: nat)
    requires
        shaped(a),
        gen_sent(a) < g,
    ensures
        from_first(a, None, g),
{
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Sent { ps, gens, .. } ==> !(ps.last().kind is OneRtt
        && gens.last() == g)) by {
        if a[i] matches Act::Sent { ps, gens, .. } && ps.last().kind is OneRtt {
            assert(shape_ok(a[i]->Sent_ps, a[i]->Sent_gens));
            crate::key_early::lemma_gen_least(a, i);
        }
    }
}

/// Acts that send nothing.
pub proof fn lemma_phase_on(a: Seq<Act>, b: Seq<Act>, s: (nat, Option<u64>, bool))
    requires
        in_phase(a, s),
        crate::recs::unsent(a, b),
    ensures
        in_phase(b, s),
{
    lemma_from_on(a, b, s.1, s.0);
    if let Some(f) = s.1 {
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> ps.last().kind is OneRtt
            && ps.last().pn >= f ==> gens.last() == s.0) by {
            if i < a.len() {
                assert(b.take(a.len() as int)[i] == b[i]);
                assert(a[i] == b[i]);
            }
        }
    }
}

// ---- the numbers of the log -------------------------------------------------------------------------------------------------

proof fn lemma_pns_of(ps: Seq<SpecOutPacket>, k: PacketKind, n: u64)
    ensures
        packets_pns(ps, k).contains(n) <==> exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && ps[j].pn == n,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        let (s, t) = (packets_pns(q, k), packets_pns(ps, k));
        lemma_pns_of(q, k, n);
        assert(ps.last() == ps[ps.len() - 1]);
        if t.contains(n) {
            let x = choose|x: int| 0 <= x < t.len() && t[x] == n;
            if x < s.len() {
                assert(s[x] == n);
                let j = choose|j: int| 0 <= j < q.len() && (#[trigger] q[j]).kind == k && q[j].pn == n;
                assert(ps[j] == q[j]);
            }
        }
        if exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && ps[j].pn == n {
            let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && ps[j].pn == n;
            if j < q.len() {
                assert(q[j] == ps[j]);
                let x = choose|x: int| 0 <= x < s.len() && s[x] == n;
                assert(t[x] == n);
            } else {
                assert(t[t.len() - 1] == n);
            }
        }
    }
}

/// A number of the log is of one of its datagrams.
proof fn lemma_log_at(log: Seq<SpecOutDatagram>, k: PacketKind, n: u64) -> (r: (int, int))
    requires
        log_pns(log, k).contains(n),
    ensures
        0 <= r.0 < log.len() && 0 <= r.1 < log[r.0].packets.len(),
        log[r.0].packets[r.1].kind == k && log[r.0].packets[r.1].pn == n,
    decreases log.len(),
{
    let (l, d) = (log.drop_last(), log.last());
    let (s, t) = (log_pns(l, k), packets_pns(d.packets, k));
    let x = choose|x: int| 0 <= x < (s + t).len() && (s + t)[x] == n;
    if x < s.len() {
        assert(s[x] == n);
        let r = lemma_log_at(l, k, n);
        assert(l[r.0] == log[r.0]);
        r
    } else {
        assert(t[x - s.len()] == n);
        lemma_pns_of(d.packets, k, n);
        let j = choose|j: int| 0 <= j < d.packets.len() && (#[trigger] d.packets[j]).kind == k && d.packets[j].pn == n;
        (log.len() - 1, j)
    }
}

/// And those of its datagrams are in it.
proof fn lemma_log_has(log: Seq<SpecOutDatagram>, k: PacketKind, m: int, j: int)
    requires
        0 <= m < log.len(),
        0 <= j < log[m].packets.len(),
        log[m].packets[j].kind == k,
    ensures
        log_pns(log, k).contains(log[m].packets[j].pn),
    decreases log.len(),
{
    let (l, d, n) = (log.drop_last(), log.last(), log[m].packets[j].pn);
    let (s, t) = (log_pns(l, k), packets_pns(d.packets, k));
    if m < l.len() {
        assert(l[m] == log[m]);
        lemma_log_has(l, k, m, j);
        let x = choose|x: int| 0 <= x < s.len() && s[x] == n;
        assert((s + t)[x] == n);
    } else {
        assert(d.packets[j].kind == k);
        lemma_pns_of(d.packets, k, n);
        let x = choose|x: int| 0 <= x < t.len() && t[x] == n;
        assert((s + t)[s.len() + x] == n);
    }
}

/// One datagram more: its numbers are above those before it.
proof fn lemma_pns_rise(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, k: PacketKind, next: u64, n: u64, j: int)
    requires
        quic::conn::pns_ok(log_pns(log.push(d), k), next),
        log_pns(log, k).contains(n),
        0 <= j < d.packets.len(),
        d.packets[j].kind == k,
    ensures
        n < d.packets[j].pn,
{
    let (s, t) = (log_pns(log, k), packets_pns(d.packets, k));
    assert(log.push(d).drop_last() =~= log);
    lemma_pns_of(d.packets, k, d.packets[j].pn);
    let x = choose|x: int| 0 <= x < s.len() && s[x] == n;
    let y = choose|y: int| 0 <= y < t.len() && t[y] == d.packets[j].pn;
    assert((s + t)[x] == n && (s + t)[s.len() + y] == d.packets[j].pn);
}

// ---- the acts and the log ---------------------------------------------------------------------------------------------------

/// Datagram `m` of those sent is an act.
proof fn lemma_act_of(a: Seq<Act>, m: int) -> (i: int)
    requires
        0 <= m < sents(a).len(),
    ensures
        0 <= i < a.len() && a[i] is Sent && a[i]->Sent_ps == sents(a)[m],
    decreases a.len(),
{
    let b = a.drop_last();
    if m < sents(b).len() {
        let i = lemma_act_of(b, m);
        assert(a[i] == b[i]);
        i
    } else {
        a.len() - 1
    }
}

/// And the packets of an act that sent are a datagram's.
proof fn lemma_of_act(a: Seq<Act>, i: int) -> (m: int)
    requires
        0 <= i < a.len() && a[i] is Sent,
    ensures
        0 <= m < sents(a).len() && sents(a)[m] == a[i]->Sent_ps,
    decreases a.len(),
{
    let b = a.drop_last();
    if i < b.len() {
        assert(a[i] == b[i]);
        lemma_of_act(b, i)
    } else {
        sents(a).len() - 1
    }
}

/// `sents` of one datagram more.
pub proof fn lemma_sents_push(a: Seq<Act>, x: Act, p: SpecQuicServer, q: SpecQuicServer)
    requires
        sents(a) == sent_log(p),
        x is Sent,
        q.h3s.conn.v_out_log().len() > 0,
        q.h3s.conn.v_out_log() == p.h3s.conn.v_out_log().push(q.h3s.conn.v_out_log().last()),
        x->Sent_ps == q.h3s.conn.v_out_log().last().packets,
    ensures
        sents(a.push(x)) == sent_log(q),
{
    assert(a.push(x).drop_last() =~= a);
    assert(sent_log(q) =~= sent_log(p).push(x->Sent_ps));
}

/// A datagram sent from `p`: its 1-RTT packet is numbered above every one before it.
#[verifier::spinoff_prover]
proof fn lemma_above(a: Seq<Act>, x: Act, p: SpecQuicServer, q: SpecQuicServer, i: int)
    requires
        shaped(a),
        sents(a) == sent_log(p),
        x is Sent,
        q.h3s.conn.v_out_log().len() > 0,
        q.h3s.conn.v_out_log() == p.h3s.conn.v_out_log().push(q.h3s.conn.v_out_log().last()),
        x->Sent_ps == q.h3s.conn.v_out_log().last().packets,
        x->Sent_ps.len() > 0,
        quic::api_spec::p4d_pipe::pn_inv(q.h3s.conn),
        0 <= i < a.len() && a[i] is Sent,
        a[i]->Sent_ps.last().kind is OneRtt,
        x->Sent_ps.last().kind is OneRtt,
    ensures
        a[i]->Sent_ps.last().pn < x->Sent_ps.last().pn,
{
    let (k, y, log, d) = (PacketKind::OneRtt, a[i]->Sent_ps, p.h3s.conn.v_out_log(), q.h3s.conn.v_out_log().last());
    assert(shape_ok(y, a[i]->Sent_gens));
    let m = lemma_of_act(a, i);
    assert(sent_log(p)[m] == log[m].packets);
    lemma_log_has(log, k, m, y.len() - 1);
    reveal(quic::api_spec::p4d_pipe::pn_inv);
    let next = q.h3s.conn.v_sent(k).next_pn_spec();
    assert(quic::conn::pns_ok(log_pns(q.h3s.conn.v_out_log(), k), next));
    lemma_pns_rise(log, d, k, next, y.last().pn, x->Sent_ps.len() - 1);
}

/// So a packet more of the generation `g`, that one was sent in, is above its first.
#[verifier::spinoff_prover]
pub proof fn lemma_from_more(a: Seq<Act>, x: Act, p: SpecQuicServer, q: SpecQuicServer, n: u64, g: nat, i: int)
    requires
        from_first(a, Some(n), g),
        shaped(a),
        sents(a) == sent_log(p),
        x is Sent,
        q.h3s.conn.v_out_log().len() > 0,
        q.h3s.conn.v_out_log() == p.h3s.conn.v_out_log().push(q.h3s.conn.v_out_log().last()),
        x->Sent_ps == q.h3s.conn.v_out_log().last().packets,
        x->Sent_ps.len() > 0,
        quic::api_spec::p4d_pipe::pn_inv(q.h3s.conn),
        0 <= i < a.len() && a[i] is Sent,
        a[i]->Sent_ps.last().kind is OneRtt && a[i]->Sent_gens.last() == g,
    ensures
        from_first(a.push(x), Some(n), g),
{
    let b = a.push(x);
    if x->Sent_ps.last().kind is OneRtt {
        lemma_above(a, x, p, q, i);
    }
    assert forall|j: int| 0 <= j < b.len() implies ((#[trigger] b[j]) matches Act::Sent { ps, gens, .. } ==> (ps.last().kind is OneRtt
        && gens.last() == g ==> n <= ps.last().pn)) by {
        if j < a.len() {
            assert(b[j] == a[j]);
        } else {
            assert(b[j] == x);
        }
    }
}

/// The first of a generation.
#[verifier::spinoff_prover]
pub proof fn lemma_from_new(a: Seq<Act>, x: Act, f: Option<u64>, g: nat)
    requires
        from_first(a, None, g),
        x is Sent,
        shape_ok(x->Sent_ps, x->Sent_gens),
        first_by(None, f, x->Sent_ps),
        x->Sent_ps.last().kind is OneRtt ==> f is Some,
    ensures
        from_first(a.push(x), f, g),
{
    let b = a.push(x);
    assert forall|j: int| 0 <= j < b.len() implies ((#[trigger] b[j]) matches Act::Sent { ps, gens, .. } ==> (ps.last().kind is OneRtt
        && gens.last() == g ==> (f matches Some(n) && n <= ps.last().pn))) by {
        if j < a.len() {
            assert(b[j] == a[j]);
        } else {
            assert(b[j] == x);
        }
    }
}

/// A transmit from `p`: `v` is the key phase its packets are sealed in, `t` the one after.
#[verifier::spinoff_prover]
pub proof fn lemma_phase_sent(a: Seq<Act>, x: Act, p: SpecQuicServer, q: SpecQuicServer, v: (nat, Option<u64>, bool), t: (nat, Option<u64>, bool))
    requires
        in_phase(a, v),
        shaped(a),
        sents(a) == sent_log(p),
        x is Sent,
        shape_ok(x->Sent_ps, x->Sent_gens),
        q.h3s.conn.v_out_log().len() > 0,
        q.h3s.conn.v_out_log() == p.h3s.conn.v_out_log().push(q.h3s.conn.v_out_log().last()),
        x->Sent_ps == q.h3s.conn.v_out_log().last().packets,
        quic::api_spec::p4d_pipe::pn_inv(q.h3s.conn),
        x->Sent_ps.last().kind is OneRtt ==> x->Sent_gens.last() == v.0,
        t.0 == v.0,
        first_by(v.1, t.1, x->Sent_ps),
        x->Sent_ps.last().kind is OneRtt ==> t.1 is Some,
        v.1 is Some ==> exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent && has_gen(a[i], v.0),
    ensures
        in_phase(a.push(x), t),
{
    if v.1 is Some {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Sent && has_gen(a[i], v.0);
        assert(shape_ok(a[i]->Sent_ps, a[i]->Sent_gens));
        lemma_from_more(a, x, p, q, v.1->Some_0, v.0, i);
    } else {
        lemma_from_new(a, x, t.1, v.0);
    }
    let (b, k, ps) = (a.push(x), PacketKind::OneRtt, x->Sent_ps);
    let (log, d) = (p.h3s.conn.v_out_log(), q.h3s.conn.v_out_log().last());
    if let Some(f) = t.1 {
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> ps.last().kind is OneRtt
            && ps.last().pn >= f ==> gens.last() == t.0) by {
            if i < a.len() && a[i] is Sent && a[i]->Sent_ps.last().kind is OneRtt {
                assert(b[i] == a[i]);
                let y = a[i]->Sent_ps;
                assert(shape_ok(y, a[i]->Sent_gens));
                if t.1 != v.1 {
                    let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind is OneRtt && t.1 == Some(ps[j].pn);
                    let m = lemma_of_act(a, i);
                    assert(sent_log(p)[m] == log[m].packets);
                    lemma_log_has(log, k, m, y.len() - 1);
                    reveal(quic::api_spec::p4d_pipe::pn_inv);
                    let next = q.h3s.conn.v_sent(k).next_pn_spec();
                    assert(quic::conn::pns_ok(log_pns(q.h3s.conn.v_out_log(), k), next));
                    lemma_pns_rise(log, d, k, next, y.last().pn, j);
                }
            }
        }
    }
}

// ---- the acknowledgment -----------------------------------------------------------------------------------------------------

/// What the acts opened has its frames among those received.
proof fn lemma_frame_in(h: Seq<Ev>, a: Seq<Act>, i: int, f: SpecFrame) -> (x: int)
    requires
        0 <= i < a.len() && a[i] is Opened,
        a[i]->Opened_p.frames.contains(f),
    ensures
        0 <= x < frames_in(h, a).len(),
        frames_in(h, a)[x].k == a[i]->Opened_p.kind && frames_in(h, a)[x].f == f,
    decreases a.len(),
{
    let b = a.drop_last();
    if i < b.len() {
        assert(b[i] == a[i]);
        let x = lemma_frame_in(h, b, i, f);
        assert(frames_in(h, a)[x] == frames_in(h, b)[x]);
        x
    } else {
        let y = choose|y: int| 0 <= y < a[i]->Opened_p.frames.len() && a[i]->Opened_p.frames[y] == f;
        frames_in(h, b).len() + y
    }
}

/// A packet that the connection's log has acknowledged is so by the acts.
#[verifier::spinoff_prover]
proof fn lemma_ack_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, n: u64)
    requires
        told_by(h, cfg.chains, l, log),
        ack_in(log, n),
    ensures
        ack_got(h, l.acts, PacketKind::OneRtt, n),
{
    let (a, x) = (l.acts, raw(h, l.acts));
    let (i, f) = choose|i: int, f: quic::ack::SpecAck| 0 <= i < log.len() && log[i] is Got && #[trigger] log[i]->Got_p.frames.contains(SpecFrame::Ack(f))
        && log[i]->Got_p.kind is OneRtt && quic::ack::ack_contains(f, n);
    assert(norm(x) == norm(log)) by {
        reveal(told_by);
    }
    let m = crate::heard_fold::lemma_twin(log, x, i);
    assert(x[m] == raw1(h, a[m]));
    assert(a[m] is Opened && a[m]->Opened_p == log[i]->Got_p);
    let y = lemma_frame_in(h, a, m, SpecFrame::Ack(f));
    assert(frames_in(h, a)[y].k is OneRtt);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// Where quictls has a packet of the key phase acknowledged, the acts sent one in its generation, and opened the frame.
#[verifier::spinoff_prover]
pub proof fn lemma_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecQuicServer, n: u64)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, p.log),
        acked_since(p, n),
        shaped(a),
        sents(a) == sent_log(p),
        in_phase(a, kp_sum(p.kp)),
    ensures
        gen_acked(h, a, kp_sum(p.kp).0),
{
    let k = PacketKind::OneRtt;
    lemma_ack_heard(h, cfg, Life { acts: a, ..l }, p.log, n);
    let (m, j) = lemma_log_at(p.h3s.conn.v_out_log(), k, n);
    assert(sent_log(p)[m] == p.h3s.conn.v_out_log()[m].packets);
    let i = lemma_act_of(a, m);
    let ps = a[i]->Sent_ps;
    assert(shape_ok(ps, a[i]->Sent_gens));
    assert(ps[j].kind is OneRtt);
    assert(j == ps.len() - 1);
    assert(a[i]->Sent_ps[j].pn == n && a[i]->Sent_gens[j] == kp_sum(p.kp).0);
}

} // verus!
