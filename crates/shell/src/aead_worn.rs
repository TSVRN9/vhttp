//! A close with AEAD_LIMIT_REACHED has its reason in the history and the acts (RFC 9001 §6.6; clause D1, `aead_cause.rs`): quictls closes
//! with it only for a cause its log and key phase give (`quictls::worn_out::due_cause`, `tx_cause`), the packets it counts as failed, taken
//! or kept for later are at most those that came for the life (`reach`), and the packets it sealed at most those of the acts. By induction
//! over the run (`gens::slots_led`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::attributed::all_for;
use crate::exact::*;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::heard::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::phase::*;
use crate::recs::unsent;
use crate::recovered::chain_of;
use crate::sealed::*;
use crate::theorem::*;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::p4d::{integ_limit, ku_close_at, SpecKeyPhase};
use quic::datagram::{PathId, SpecOutPacket};
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::*;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_kp::qs_updated;
use quictls::api_spec::qs_rest::all_in;
use quictls::api_spec::qs_sealed::{gen_now, has_one_rtt};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::ran_ok;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::glue::TlsCall;
use quictls::qsg::recs::last_dgram;
use quictls::why_known::{app_call, called, lemma_accept_known, lemma_close_by, lemma_spend_step, lemma_transmit_known, lemma_why_more, reasoned_by, why_so};
use quictls::worn_out::*;

verus! {

// =====================================================================================================================
// The counts
// =====================================================================================================================

/// The packets among the first `n` events in datagrams that `o` gives life `j`.
pub open spec fn pkts_by(h: Seq<Ev>, o: Map<int, int>, j: int, n: int) -> nat
    decreases n,
{
    if n <= 0 || n > h.len() {
        0
    } else {
        pkts_by(h, o, j, n - 1) + match h[n - 1] {
            Ev::Recv { bytes, .. } if o.contains_key(n - 1) && o[n - 1] == j => pkts_from(bytes, 0),
            _ => 0,
        }
    }
}

/// The keys last sent with had sealed all they may by the acts `a`, and by the log no update of ours was possible (`stuck_by`): `n` is the
/// first packet sent with them. `done` says whether the handshake is complete.
pub open spec fn key_held_by(a: Seq<Act>, log: Seq<TlsCall>, done: bool, n: u64) -> bool {
    let g = gen_sent(a);
    &&& shaped(a)
    &&& sealed(a, PacketKind::OneRtt, g) >= ku_close_at()
    &&& stuck_by(log, done, g, Some(n))
    &&& from_first(a, Some(n), g)
}

pub open spec fn stuck(a: Seq<Act>, log: Seq<TlsCall>, done: bool) -> bool {
    exists|n: u64| #[trigger] key_held_by(a, log, done, n)
}

/// More packets came than the log took, by more than the integrity limit: that many failed, or were none it had keys for.
pub open spec fn failed_out(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, log: Seq<TlsCall>) -> bool {
    pkts_by(h, o, j, n) > integ_limit() + got_pkts(log).len()
}

/// The reason for AEAD_LIMIT_REACHED, by the log `log` and what `o` gives life `j` of the first `n` events.
pub open spec fn worn_so(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, log: Seq<TlsCall>, done: bool) -> bool {
    failed_out(h, o, j, n, log) || stuck(a, log, done)
}

/// So of the connection `q`, which, if it is for its keys, is still in the phase of the last ones used.
pub open spec fn worn_by(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer) -> bool {
    failed_out(h, o, j, n, q.log) || stuck(a, q.log, q.tls.hs.phase is Complete) && in_last(a, q.kp)
}

pub open spec fn in_last(a: Seq<Act>, kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(k) ==> k.gen == gen_sent(a)
}

/// The counts of connection `q` are within those of its life `j`, whose acts are `a`, and a close for the limits has its reason there.
#[verifier::opaque]
pub open spec fn worn_told(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& is_open(q) ==> reach(q) <= pkts_by(h, o, j, h.len() as int)
    &&& (q.kp matches Some(k) ==> k.sent <= sealed(a, PacketKind::OneRtt, k.gen))
    &&& all_in(q.kp, q.log)
    &&& why_so(false, worn_by(h, o, j, h.len() as int, a, q), q)
}

/// More owners, more events and a longer history only add.
pub proof fn lemma_pkts_more(h: Seq<Ev>, h2: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, m: int)
    requires
        h.is_prefix_of(h2),
        o.submap_of(o2),
        0 <= n <= m <= h2.len(),
        n <= h.len(),
    ensures
        pkts_by(h, o, j, n) <= pkts_by(h2, o2, j, m),
    decreases m,
{
    if n < m {
        lemma_pkts_more(h, h2, o, o2, j, n, m - 1);
    } else if n > 0 {
        lemma_pkts_more(h, h2, o, o2, j, n - 1, n - 1);
        assert(h2[n - 1] == h2.take(h.len() as int)[n - 1]);
        if o.contains_key(n - 1) {
            crate::lives::lemma_sub(o, o2, n - 1);
        }
    }
}

proof fn lemma_sealed_grows(a: Seq<Act>, b: Seq<Act>, g: nat)
    requires
        a.is_prefix_of(b),
    ensures
        sealed(a, PacketKind::OneRtt, g) <= sealed(b, PacketKind::OneRtt, g),
    decreases b.len(),
{
    if a.len() < b.len() {
        let c = b.drop_last();
        assert(a =~= c.take(a.len() as int)) by {
            assert(a =~= b.take(a.len() as int));
        }
        lemma_sealed_grows(a, c, g);
    } else {
        assert(a =~= b);
    }
}

proof fn lemma_sealed_push(a: Seq<Act>, x: Act, i: int)
    requires
        x matches Act::Sent { ps, .. } && 0 <= i < ps.len() && ps[i].kind is OneRtt,
    ensures
        sealed(a.push(x), PacketKind::OneRtt, x->Sent_gens[i]) == sealed(a, PacketKind::OneRtt, x->Sent_gens[i]) + 1,
{
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert(b.last() == x);
    assert(x->Sent_ps[i].kind == PacketKind::OneRtt);
}

/// A key that sealed a packet did so in an act.
proof fn lemma_sealed_one(a: Seq<Act>, g: nat) -> (i: int)
    requires
        shaped(a),
        sealed(a, PacketKind::OneRtt, g) > 0,
    ensures
        0 <= i < a.len() && a[i] is Sent && a[i]->Sent_ps.last().kind is OneRtt && a[i]->Sent_gens.last() == g,
        g <= gen_sent(a),
    decreases a.len(),
{
    let (b, x) = (a.drop_last(), a.last());
    let i = if x is Sent && exists|j: int| 0 <= j < x->Sent_ps.len() && (#[trigger] x->Sent_ps[j]).kind == PacketKind::OneRtt && x->Sent_gens[j] == g {
        assert(a[a.len() - 1] == x);
        assert(shape_ok(x->Sent_ps, x->Sent_gens));
        a.len() - 1
    } else {
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, gens, .. } ==> shape_ok(ps, gens)) by {
            assert(a[i] == b[i]);
        }
        let i = lemma_sealed_one(b, g);
        assert(a[i] == b[i]);
        i
    };
    assert(shape_ok(a[i]->Sent_ps, a[i]->Sent_gens));
    crate::key_early::lemma_gen_least(a, i);
    i
}

/// Acts that send nothing leave the keys where they were.
#[verifier::spinoff_prover]
proof fn lemma_stuck_quiet(a: Seq<Act>, b: Seq<Act>, log: Seq<TlsCall>, done: bool)
    requires
        stuck(a, log, done),
        unsent(a, b),
    ensures
        stuck(b, log, done),
        gen_sent(b) == gen_sent(a),
{
    let n = choose|n: u64| #[trigger] key_held_by(a, log, done, n);
    crate::gens::lemma_used_on(a, b);
    lemma_from_on(a, b, Some(n), gen_sent(a));
    assert(a.is_prefix_of(b));
    lemma_sealed_grows(a, b, gen_sent(a));
    assert(key_held_by(b, log, done, n));
}

/// The key phase that quictls closes for is the last one the acts sent in.
#[verifier::spinoff_prover]
proof fn lemma_held_cause(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer)
    requires
        crate::gens::gens_told(h, a, p),
        p.kp matches Some(k) ==> k.sent <= sealed(a, PacketKind::OneRtt, k.gen),
        gen_cause(p, q),
    ensures
        stuck(a, q.log, q.tls.hs.phase is Complete),
        in_last(a, p.kp),
        in_last(a, q.kp),
{
    reveal(crate::gens::gens_told);
    let k = p.kp->Some_0;
    assert(crate::gens::unforgot(p));
    let i = lemma_sealed_one(a, k.gen);
    assert(gen_sent(a) == k.gen);
    assert(k.first_tx is Some);
    assert(key_held_by(a, q.log, q.tls.hs.phase is Complete, k.first_tx->Some_0));
}

/// An open connection that closes for the limits, once `n` packets more came: its life's acts, `b` by now, and events say why.
#[verifier::spinoff_prover]
proof fn lemma_near(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, p: SpecQuicServer, n: nat, h2: Seq<Ev>, o2: Map<int, int>, b: Seq<Act>, q: SpecQuicServer)
    requires
        worn_told(h, o, j, a, p),
        crate::gens::gens_told(h, a, p),
        is_open(p),
        due_cause(p, q, n),
        pkts_by(h, o, j, h.len() as int) + n <= pkts_by(h2, o2, j, h2.len() as int),
        unsent(a, b),
    ensures
        worn_by(h2, o2, j, h2.len() as int, b, q),
{
    reveal(worn_told);
    if !failed_out(h2, o2, j, h2.len() as int, q.log) {
        assert(gen_cause(p, q));
        lemma_held_cause(h, a, p, q);
        lemma_stuck_quiet(a, b, q.log, q.tls.hs.phase is Complete);
    }
}

/// An ended connection keeps its reason.
#[verifier::spinoff_prover]
proof fn lemma_worn_kept(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, p: SpecQuicServer, h2: Seq<Ev>, o2: Map<int, int>, b: Seq<Act>, q: SpecQuicServer)
    requires
        worn_by(h, o, j, h.len() as int, a, p),
        q.log == p.log && q.tls == p.tls,
        same_gen(p.kp, q.kp),
        pkts_by(h, o, j, h.len() as int) <= pkts_by(h2, o2, j, h2.len() as int),
        unsent(a, b),
    ensures
        worn_by(h2, o2, j, h2.len() as int, b, q),
{
    if !failed_out(h2, o2, j, h2.len() as int, q.log) {
        lemma_stuck_quiet(a, b, q.log, q.tls.hs.phase is Complete);
    }
}

/// One that is open has none to give.
proof fn lemma_open_so(w: bool, p: SpecQuicServer)
    requires
        is_open(p),
    ensures
        why_so(false, w, p),
{
    reveal(why_so);
}

// =====================================================================================================================
// One call
// =====================================================================================================================

/// The reason after a call that sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_quiet_why(h: Seq<Ev>, h2: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, b: Seq<Act>, p: SpecQuicServer,
    q: SpecQuicServer, n: nat)
    requires
        worn_told(h, o, j, a, p),
        crate::gens::gens_told(h, a, p),
        called(p, q, n),
        pkts_by(h, o, j, h.len() as int) + n <= pkts_by(h2, o2, j, h2.len() as int),
        unsent(a, b),
    ensures
        why_so(false, worn_by(h2, o2, j, h2.len() as int, b, q), q),
        is_open(q) ==> is_open(p) && reach(q) <= reach(p) + n,
        seals_none(p.kp, q.kp),
{
    hide(called);
    let w2 = worn_by(h2, o2, j, h2.len() as int, b, q);
    if is_open(p) {
        lemma_open_so(w2, p);
        if due_cause(p, q, n) {
            lemma_near(h, o, j, a, p, n, h2, o2, b, q);
        }
    } else {
        let w = worn_by(h, o, j, h.len() as int, a, p);
        assert(why_so(false, w, p)) by {
            reveal(worn_told);
        }
        lemma_why_more(false, w, true, p);
        lemma_spend_step(true, p, q, n);
        if w {
            lemma_worn_kept(h, o, j, a, p, h2, o2, b, q);
        }
        lemma_why_more(false, w, w2, p);
    }
    lemma_spend_step(w2, p, q, n);
}

/// A call that sends nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_quiet(h: Seq<Ev>, h2: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, b: Seq<Act>, p: SpecQuicServer,
    q: SpecQuicServer, n: nat)
    requires
        worn_told(h, o, j, a, p),
        crate::gens::gens_told(h, a, p),
        called(p, q, n),
        all_in(q.kp, q.log),
        pkts_by(h, o, j, h.len() as int) + n <= pkts_by(h2, o2, j, h2.len() as int),
        unsent(a, b),
    ensures
        worn_told(h2, o2, j, b, q),
{
    hide(called);
    lemma_quiet_why(h, h2, o, o2, j, a, b, p, q, n);
    reveal(worn_told);
    if let Some(k) = q.kp {
        assert(a.is_prefix_of(b));
        lemma_sealed_grows(a, b, k.gen);
    }
}

/// No call.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_same(h: Seq<Ev>, h2: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, b: Seq<Act>, q: SpecQuicServer)
    requires
        worn_told(h, o, j, a, q),
        pkts_by(h, o, j, h.len() as int) <= pkts_by(h2, o2, j, h2.len() as int),
        unsent(a, b),
    ensures
        worn_told(h2, o2, j, b, q),
{
    let (w, w2) = (worn_by(h, o, j, h.len() as int, a, q), worn_by(h2, o2, j, h2.len() as int, b, q));
    reveal(worn_told);
    if w {
        lemma_worn_kept(h, o, j, a, q, h2, o2, b, q);
    }
    lemma_why_more(false, w, w2, q);
    if let Some(k) = q.kp {
        assert(a.is_prefix_of(b));
        lemma_sealed_grows(a, b, k.gen);
    }
}

/// Nothing happened to the connection.
pub proof fn lemma_worn_later(h: Seq<Ev>, h2: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, q: SpecQuicServer)
    requires
        worn_told(h, o, j, a, q),
        h.is_prefix_of(h2),
        o.submap_of(o2),
    ensures
        worn_told(h2, o2, j, a, q),
{
    lemma_pkts_more(h, h2, o, o2, j, h.len() as int, h2.len() as int);
    assert(a =~= a.take(a.len() as int));
    lemma_worn_same(h, h2, o, o2, j, a, a, q);
}

/// The act of a datagram sent.
pub open spec fn sent_act(p: SpecQuicServer, now: u64, q: SpecQuicServer, at: int) -> Act {
    Act::Sent { at, ps: last_dgram(q).packets, gens: gens_from(p, now, last_dgram(q).packets) }
}

/// What it holds.
#[verifier::spinoff_prover]
proof fn lemma_act_sent(p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, at: int)
    requires
        transmit_step(p, now, q, Some(path), out),
    ensures
        ({
            let x = sent_act(p, now, q, at);
            let v = qs_updated(p, now, true).kp;
            &&& shape_ok(x->Sent_ps, x->Sent_gens)
            &&& x->Sent_ps.last().kind is OneRtt ==> v is Some && x->Sent_gens.last() == v->Some_0.gen
            &&& q.h3s.conn.v_out_log().len() > 0
            &&& q.h3s.conn.v_out_log() == p.h3s.conn.v_out_log().push(q.h3s.conn.v_out_log().last())
            &&& quic::api_spec::p4d_pipe::pn_inv(q.h3s.conn)
        }),
{
    let ps = last_dgram(q).packets;
    quictls::updates::lemma_transmit_shape(p, now, q, path, out);
    quictls::qsg::sends::lemma_sent_transmit(p, now, q, Some(path), out);
    crate::gens::lemma_under_keys(p, now, q, path, out);
    assert(quic::api_spec::p4d_pipe::pn_inv(q.h3s.conn)) by {
        reveal(transmit_step);
    }
    let k = ps.len() - 1;
    assert(ps[k] == ps.last());
    assert(gens_from(p, now, ps)[k] == gen_now(qs_updated(p, now, true).kp, ps[k].kind));
}

/// The keys stay worn through a datagram sent with them.
#[verifier::spinoff_prover]
proof fn lemma_stuck_sent(h: Seq<Ev>, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, at: int, log: Seq<TlsCall>, done: bool)
    requires
        crate::gens::gens_told(h, a, p),
        transmit_step(p, now, q, Some(path), out),
        stuck(a, log, done),
        in_last(a, p.kp),
        qs_updated(p, now, true).kp == p.kp,
    ensures
        stuck(a.push(sent_act(p, now, q, at)), log, done),
        gen_sent(a.push(sent_act(p, now, q, at))) == gen_sent(a),
{
    hide(qs_updated);
    let (x, g) = (sent_act(p, now, q, at), gen_sent(a));
    let b = a.push(x);
    let n = choose|n: u64| #[trigger] key_held_by(a, log, done, n);
    lemma_act_sent(p, now, q, path, out, at);
    assert(sents(a) == sent_log(p)) by {
        reveal(crate::gens::gens_told);
    }
    let i = lemma_sealed_one(a, g);
    lemma_from_more(a, x, p, q, n, g, i);
    crate::gens::lemma_used_push(a, x);
    assert(b.drop_last() =~= a && b.last() == x);
    assert(a =~= b.take(a.len() as int));
    lemma_sealed_grows(a, b, g);
    assert(key_held_by(b, log, done, n));
}

/// Why a transmit closes for the limits, before its datagram and after.
#[verifier::spinoff_prover]
proof fn lemma_sent_why(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, at: int)
    requires
        worn_told(h, o, j, a, p),
        crate::gens::gens_told(h, a, p),
        transmit_step(p, now, q, Some(path), out),
    ensures
        ({
            let (n, b) = (h.len() as int, a.push(sent_act(p, now, q, at)));
            let c = is_open(p) && tx_cause(p, qs_updated(p, now, true), q);
            &&& why_so(false, worn_by(h, o, j, n, a, q), p) && why_so(false, worn_by(h, o, j, n, b, q), p)
            &&& c ==> worn_by(h, o, j, n, a, q) && worn_by(h, o, j, n, b, q)
        }),
{
    hide(qs_updated);
    let (n, b) = (h.len() as int, a.push(sent_act(p, now, q, at)));
    let (w, wa, wb) = (worn_by(h, o, j, n, a, p), worn_by(h, o, j, n, a, q), worn_by(h, o, j, n, b, q));
    let done = q.tls.hs.phase is Complete;
    let v = qs_updated(p, now, true);
    lemma_transmit_spent(p, now, q, Some(path), out);
    if is_open(p) {
        lemma_open_so(wa, p);
        lemma_open_so(wb, p);
        if tx_cause(p, v, q) && !failed_out(h, o, j, n, q.log) {
            reveal(worn_told);
            assert(gen_cause(p, q) && v.kp == p.kp);
            lemma_held_cause(h, a, p, q);
            lemma_stuck_sent(h, a, p, now, q, path, out, at, q.log, done);
        }
    } else {
        assert(why_so(false, w, p)) by {
            reveal(worn_told);
        }
        if w && !failed_out(h, o, j, n, q.log) {
            lemma_stuck_sent(h, a, p, now, q, path, out, at, q.log, done);
        }
        lemma_why_more(false, w, wa, p);
        lemma_why_more(false, w, wb, p);
    }
}

/// What a datagram seals is counted.
#[verifier::spinoff_prover]
proof fn lemma_sent_count(a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, at: int)
    requires
        p.kp matches Some(k) ==> k.sent <= sealed(a, PacketKind::OneRtt, k.gen),
        transmit_step(p, now, q, Some(path), out),
    ensures
        q.kp matches Some(k) ==> k.sent <= sealed(a.push(sent_act(p, now, q, at)), PacketKind::OneRtt, k.gen),
{
    hide(qs_updated);
    let ps = last_dgram(q).packets;
    let x = sent_act(p, now, q, at);
    let b = a.push(x);
    assert(a =~= b.take(a.len() as int) && b.drop_last() =~= a);
    lemma_transmit_spent(p, now, q, Some(path), out);
    if let Some(y) = q.kp {
        lemma_sealed_grows(a, b, y.gen);
        if has_one_rtt(ps) {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt;
            assert(x->Sent_gens[i] == y.gen);
            lemma_sealed_push(a, x, i);
        }
    }
}

/// A datagram sent.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_sent(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, path: PathId, out: Seq<u8>, at: int)
    requires
        worn_told(h, o, j, a, p),
        crate::gens::gens_told(h, a, p),
        transmit_step(p, now, q, Some(path), out),
    ensures
        worn_told(h, o, j, a.push(sent_act(p, now, q, at)), q),
        has_close(last_dgram(q).packets) ==> reasoned_by(worn_by(h, o, j, h.len() as int, a, q), q),
{
    hide(qs_updated);
    hide(tx_cause);
    let ps = last_dgram(q).packets;
    let b = a.push(sent_act(p, now, q, at));
    let (wa, wb) = (worn_by(h, o, j, h.len() as int, a, q), worn_by(h, o, j, h.len() as int, b, q));
    lemma_sent_why(h, o, j, a, p, now, q, path, out, at);
    lemma_transmit_known(false, wb, p, now, q, Some(path), out);
    if has_close(ps) {
        let (m, x) = choose|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && #[trigger] ps[m].frames[x] is ConnectionClose;
        assert(last_dgram(q).packets[m].frames[x] is ConnectionClose);
        lemma_close_by(wa, p, now, q, Some(path), out);
    }
    lemma_transmit_spent(p, now, q, Some(path), out);
    reveal(worn_told);
    lemma_sent_count(a, p, now, q, path, out, at);
}

/// A transmit with nothing to send.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_unsent(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, p: SpecQuicServer, now: u64, q: SpecQuicServer, out: Seq<u8>)
    requires
        worn_told(h, o, j, a, p),
        crate::gens::gens_told(h, a, p),
        transmit_step(p, now, q, None, out),
    ensures
        worn_told(h, o, j, a, q),
{
    let (w, w2) = (worn_by(h, o, j, h.len() as int, a, p), worn_by(h, o, j, h.len() as int, a, q));
    lemma_transmit_spent(p, now, q, None, out);
    assert(a.take(a.len() as int) =~= a);
    reveal(worn_told);
    if is_open(p) {
        lemma_open_so(w2, p);
        if tx_cause(p, p, q) {
            lemma_near(h, o, j, a, p, 0, h, o, a, q);
        }
    } else {
        if w {
            lemma_worn_kept(h, o, j, a, p, h, o, a, q);
        }
        lemma_why_more(false, w, w2, p);
    }
    lemma_transmit_known(false, w2, p, now, q, None, out);
}

/// A connection just accepted.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_born(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams,
    q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
        h.len() > 0,
        h.last() is Recv && ev_data(h.last()) == d,
        o.contains_key(h.len() - 1) && o[h.len() - 1] == j,
        all_in(q.kp, q.log),
    ensures
        worn_told(h, o, j, a, q),
{
    lemma_accept_known(d, 0, now, r, tp, q, ev);
    lemma_accept_spent(d, 0, now, r, tp, q, ev);
    lemma_why_more(false, false, worn_by(h, o, j, h.len() as int, a, q), q);
    reveal(worn_told);
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// What a unit that does not send for it does to slot `c`, by the packets of a datagram it was given.
#[verifier::spinoff_prover]
proof fn lemma_slot_called(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (d: Option<Seq<u8>>)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u matches Unit::Transmit { slot, .. } && slot == c),
    ensures
        ({
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            match d {
                Some(x) => called(p, q, pkts_from(x, 0)) && (u matches Unit::Datagram { d, from, now, rnd } && d == x && route_spec(old.route, d)
                    == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new) && new.hist == old.hist.push(Ev::Recv { now, from, bytes: d })),
                None => p == q || called(p, q, 0),
            }
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_called(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                assert(timeout_step(p, now, rnd.conn, q, ev));
            }
            None
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                assert(pump_step(p, now, rnd, q, ev, prog));
            }
            None
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            None
        },
        Unit::Slot { c: e } => {
            if e == c && shell_answered(p, q) {
                let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
                    #[trigger] respond_step(p, id, resp, fin, q, ev, r);
                assert(respond_step(p, id, resp, fin, q, ev, r));
            }
            None
        },
        _ => None,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_called(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId) -> (x: Option<Seq<u8>>)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        ({
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            match x {
                Some(y) => y == d && called(p, q, pkts_from(d, 0)) && route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(
                    old, c, d, from, now, rnd, new) && new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
                None => p == q || called(p, q, 0),
            }
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match route_spec(old.route, d) {
        SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            assert(receive_step(p, d, path, now, rnd, q, ev));
            Some(d)
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
            assert(qs_reset_step(p, tail, now, q, ev));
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

/// The datagram that a connection was given is its life's.
#[verifier::spinoff_prover]
proof fn lemma_given_own(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, w: World)
    requires
        world_ok(old, w),
        u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
            && new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
    ensures
        ({
            let (o2, n) = (acts_next(old, u, new, w).owner, old.hist.len() as int);
            o2.contains_key(n) && o2[n] == w.who[c]
        }),
{
    hide(delivered);
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
    let n = old.hist.len() as int;
    assert(old.slots.contains_key(c)) by {
        reveal(delivered);
    }
    assert(!w.owner.contains_key(n));
    assert(vstd::set_lib::set_int_range(n, n + 1).contains(n));
}

/// The packets of the datagram that a unit gave slot `c`, if it did, are counted for its life.
#[verifier::spinoff_prover]
proof fn lemma_unit_pkts(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, w: World) -> (k: nat)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u matches Unit::Transmit { slot, .. } && slot == c),
        world_ok(old, w),
        w.who.contains_key(c),
    ensures
        old.slots[c].q == new.slots[c].q || called(old.slots[c].q, new.slots[c].q, k),
        pkts_by(old.hist, w.owner, w.who[c], old.hist.len() as int) + k <= pkts_by(
            new.hist, acts_next(old, u, new, w).owner, w.who[c], new.hist.len() as int),
{
    let x = lemma_slot_called(old, u, new, c);
    lemma_given_pkts(old, u, new, c, w, x)
}

/// So too, of the datagram `x`.
#[verifier::spinoff_prover]
proof fn lemma_given_pkts(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, w: World, x: Option<Seq<u8>>) -> (k: nat)
    requires
        old.hist.is_prefix_of(new.hist),
        world_ok(old, w),
        w.who.contains_key(c),
        x matches Some(d) ==> (u matches Unit::Datagram { d: y, from, now, rnd } && y == d && route_spec(old.route, d) == SpecRoute::Existing(c)
            && delivered(old, c, d, from, now, rnd, new) && new.hist == old.hist.push(Ev::Recv { now, from, bytes: d })),
    ensures
        k == match x {
            Some(d) => pkts_from(d, 0),
            None => 0,
        },
        pkts_by(old.hist, w.owner, w.who[c], old.hist.len() as int) + k <= pkts_by(
            new.hist, acts_next(old, u, new, w).owner, w.who[c], new.hist.len() as int),
{
    let (j, n, o2) = (w.who[c], old.hist.len() as int, acts_next(old, u, new, w).owner);
    crate::amps::lemma_owner_on(old, u, new, w);
    match x {
        Some(d) => {
            lemma_pkts_more(old.hist, new.hist, w.owner, o2, j, n, n);
            lemma_given_own(old, u, new, c, w);
            assert(pkts_by(new.hist, o2, j, n + 1) == pkts_by(new.hist, o2, j, n) + pkts_from(d, 0));
            pkts_from(d, 0)
        },
        None => {
            lemma_pkts_more(old.hist, new.hist, w.owner, o2, j, n, new.hist.len() as int);
            0
        },
    }
}

/// One unit, for a slot it does not send for.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, w: World, b: Seq<Act>)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u matches Unit::Transmit { slot, .. } && slot == c),
        world_ok(old, w),
        w.who.contains_key(c),
        worn_told(old.hist, w.owner, w.who[c], w.ls[w.who[c]].acts, old.slots[c].q),
        crate::gens::gens_told(old.hist, w.ls[w.who[c]].acts, old.slots[c].q),
        all_in(new.slots[c].q.kp, new.slots[c].q.log),
        unsent(w.ls[w.who[c]].acts, b),
    ensures
        worn_told(new.hist, acts_next(old, u, new, w).owner, w.who[c], b, new.slots[c].q),
{
    let k = lemma_unit_pkts(old, u, new, c, w);
    let o2 = acts_next(old, u, new, w).owner;
    if old.slots[c].q == new.slots[c].q {
        lemma_worn_same(old.hist, new.hist, w.owner, o2, w.who[c], w.ls[w.who[c]].acts, b, old.slots[c].q);
    } else {
        lemma_worn_quiet(old.hist, new.hist, w.owner, o2, w.who[c], w.ls[w.who[c]].acts, b, old.slots[c].q, new.slots[c].q, k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_begun_as(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d) is NewInitial && new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }),
        new_slot(old, new) == c,
{
    let (d0, now0, r0, tp0, ev0) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(initial_ok(old, d, from, now, rnd, new));
    assert(accepted(old, d, from, now, rnd, new));
}

/// The slot that a unit began leads the newest life, whose first datagram is the unit's.
#[verifier::spinoff_prover]
proof fn lemma_begun_own(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, w: World)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        ({
            let (w2, n) = (acts_next(old, u, new, w), old.hist.len() as int);
            u is Datagram && new.hist.len() == n + 1 && new.hist[n] is Recv && ev_data(new.hist[n]) == u->Datagram_d && w2.owner.contains_key(n)
                && w2.owner[n] == w2.who[c]
        }),
{
    hide(unit_ok);
    lemma_begun_as(old, u, new, c);
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
}

/// A slot that the unit began.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_begun(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, w: World, w2: World)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        w2.who.contains_key(c),
        w2.who == acts_next(old, u, new, w).who && w2.owner == acts_next(old, u, new, w).owner,
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        all_in(new.slots[c].q.kp, new.slots[c].q.log),
    ensures
        worn_told(new.hist, w2.owner, w2.who[c], w2.ls[w2.who[c]].acts, new.slots[c].q),
{
    let q = new.slots[c].q;
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_begun_own(old, u, new, c, w);
    lemma_worn_born(new.hist, w2.owner, w2.who[c], w2.ls[w2.who[c]].acts, d, now, r, tp, q, ev);
}

/// The states of a transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_chain_worn(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, o: Map<int, int>, j: int, a: Seq<Act>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        chain_of(old, c, now, new) == (chain, paths),
        worn_told(old.hist, o, j, a, old.slots[c].q),
        crate::gens::gens_told(old.hist, a, old.slots[c].q),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        worn_told(old.hist, o, j, a + chain_acts(old, c, now, new).take(m), chain[m]),
        m > 0 && has_close(chain_acts(old, c, now, new)[m - 1]->Sent_ps) ==> reasoned_by(worn_by(old.hist, o, j, old.hist.len() as int, a + chain_acts(
            old, c, now, new).take(m - 1), chain[m]), chain[m]),
    decreases m,
{
    hide(worn_by);
    let xs = chain_acts(old, c, now, new);
    if m == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        lemma_chain_worn(old, c, now, new, chain, paths, o, j, a, m - 1);
        lemma_chain_dgram(old, c, now, new, chain, paths, m - 1);
        let n = old.hist.len() as int;
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m - 1));
        let b = a + xs.take(m - 1);
        crate::gens::lemma_chain_told(old, c, now, new, chain, paths, a, m - 1);
        lemma_worn_sent(old.hist, o, j, b, chain[m - 1], now, chain[m], paths[m - 1], ev_data(new.hist[n + m - 1]), n + m - 1);
        assert(b.push(xs[m - 1]) =~= a + xs.take(m));
    }
}

/// What gives the reason gives it to the end of the unit.
#[verifier::spinoff_prover]
proof fn lemma_chain_reasoned(w: bool, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        reasoned_by(w, chain[m]),
        0 <= m <= i <= new.hist.len() - old.hist.len() + 1,
    ensures
        reasoned_by(w, chain[i]),
    decreases i,
{
    if m < i {
        let k = new.hist.len() - old.hist.len();
        lemma_chain_reasoned(w, old, c, now, new, chain, paths, m, i - 1);
        assert(why_so(true, w, chain[i - 1])) by {
            reveal(why_so);
        }
        if i <= k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
            lemma_transmit_known(true, w, chain[i - 1], now, chain[i], Some(paths[i - 1]), ev_data(new.hist[old.hist.len() + i - 1]));
        } else if chain[k + 1] != chain[k] {
            lemma_transmit_known(true, w, chain[k], now, chain[k + 1], None, Seq::empty());
        }
        reveal(why_so);
    }
}

/// They call TLS no more and take nothing.
#[verifier::spinoff_prover]
proof fn lemma_chain_log(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len() + 1,
    ensures
        chain[m].log == old.slots[c].q.log && chain[m].tls == old.slots[c].q.tls,
    decreases m,
{
    let k = new.hist.len() - old.hist.len();
    if m > 0 {
        lemma_chain_log(old, c, now, new, chain, paths, m - 1);
        if m <= k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, m - 1));
            lemma_transmit_spent(chain[m - 1], now, chain[m], Some(paths[m - 1]), ev_data(new.hist[old.hist.len() + m - 1]));
        } else if chain[k + 1] != chain[k] {
            lemma_transmit_spent(chain[k], now, chain[k + 1], None, Seq::empty());
        }
    }
}

/// A transmit unit, for the slot it sends for.
#[verifier::spinoff_prover]
pub proof fn lemma_worn_transmit(old: SpecServer, c: ConnId, now: u64, new: SpecServer, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist),
        o.submap_of(o2),
        worn_told(old.hist, o, j, a, old.slots[c].q),
        crate::gens::gens_told(old.hist, a, old.slots[c].q),
    ensures
        worn_told(new.hist, o2, j, a + chain_acts(old, c, now, new), new.slots[c].q),
{
    let k = new.hist.len() - old.hist.len();
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_chain_worn(old, c, now, new, chain, paths, o, j, a, k);
    let xs = chain_acts(old, c, now, new);
    assert(xs.take(k) =~= xs);
    if chain[k + 1] != chain[k] {
        crate::gens::lemma_chain_told(old, c, now, new, chain, paths, a, k);
        lemma_worn_unsent(old.hist, o, j, a + xs, chain[k], now, chain[k + 1], Seq::empty());
    }
    lemma_pkts_more(old.hist, new.hist, o, o2, j, old.hist.len() as int, new.hist.len() as int);
    assert((a + xs).take((a + xs).len() as int) =~= a + xs);
    lemma_worn_same(old.hist, new.hist, o, o2, j, a + xs, a + xs, new.slots[c].q);
}

// =====================================================================================================================
// A close
// =====================================================================================================================

/// If the datagram `ps`, sent after the acts `a` of life `j`, has a close, the record of `q` gives its reason, by the limits of a life
/// that `o` gives its datagrams.
#[verifier::opaque]
pub open spec fn aead_so(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer) -> bool {
    has_close(ps) ==> ran_ok(q.log, q.tls) && reasoned_by(worn_so(h, o, j, turn_end(h, a) as int, a, q.log, q.tls.hs.phase is Complete), q)
}

/// With more owners it stays so.
pub proof fn lemma_aead_more(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        o.submap_of(o2),
    ensures
        forall|q: SpecQuicServer| #[trigger] aead_so(h, o, j, a, ps, q) ==> aead_so(h, o2, j, a, ps, q),
{
    reveal(aead_so);
    let n = turn_end(h, a) as int;
    if 0 <= n <= h.len() {
        assert(h =~= h.take(h.len() as int));
        lemma_pkts_more(h, h, o, o2, j, n, n);
    }
}

/// Acts that are datagrams sent read no clock.
proof fn lemma_tick_sends(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        last_tick(a + xs) == last_tick(a),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_tick_sends(a, xs.drop_last());
        assert((a + xs).drop_last() =~= a + xs.drop_last());
        assert((a + xs).last() == xs.last());
    } else {
        assert(a + xs =~= a);
    }
}

/// Each datagram of a transmit unit.
#[verifier::spinoff_prover]
pub proof fn lemma_aead_unit(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, o: Map<int, int>, o2: Map<int, int>, j: int, a: Seq<Act>, m: int)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(h),
        o.submap_of(o2),
        worn_told(old.hist, o, j, a, old.slots[c].q),
        crate::gens::gens_told(old.hist, a, old.slots[c].q),
        ran_ok(old.slots[c].q.log, old.slots[c].q.tls),
        0 <= m < new.hist.len() - old.hist.len(),
        old.hist.len() <= turn_end(h, a) <= h.len(),
    ensures
        ({
            let xs = chain_acts(old, c, now, new);
            aead_so(h, o2, j, a + xs.take(m), xs[m]->Sent_ps, new.slots[c].q)
        }),
{
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let xs = chain_acts(old, c, now, new);
    let b = a + xs.take(m);
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    lemma_chain_worn(old, c, now, new, chain, paths, o, j, a, m + 1);
    lemma_tick_sends(a, xs.take(m));
    assert(turn_end(h, b) == turn_end(h, a));
    lemma_pkts_more(old.hist, h, o, o2, j, n, turn_end(h, a) as int);
    reveal(aead_so);
    if has_close(xs[m]->Sent_ps) {
        lemma_chain_log(old, c, now, new, chain, paths, m + 1);
        lemma_chain_log(old, c, now, new, chain, paths, k + 1);
        let (w, q) = (worn_by(old.hist, o, j, n, b, chain[m + 1]), new.slots[c].q);
        lemma_chain_reasoned(w, old, c, now, new, chain, paths, m + 1, k + 1);
        assert(chain[k + 1] == q);
        assert(q.log == chain[m + 1].log && q.tls == chain[m + 1].tls);
        assert(w ==> worn_so(h, o2, j, turn_end(h, b) as int, b, q.log, q.tls.hs.phase is Complete));
    }
}

// =====================================================================================================================
// By the history alone
// =====================================================================================================================

/// `master::packets_from` counts by the places of the packets.
proof fn lemma_packets_same(d: Seq<u8>, n: nat)
    requires
        nth_off(d, n) >= n || nth_off(d, n) >= d.len(),
    ensures
        pkts_from(d, nth_off(d, n)) <= packets_from(d, n),
    decreases d.len() - n,
{
    let off = nth_off(d, n);
    if off < d.len() && n < d.len() {
        assert(nth_off(d, n + 1) == packet_after(d, off));
        assert(packet_after(d, off) == quic::api_spec::opened::packet_after(d, off));
        lemma_packets_same(d, n + 1);
    }
}

pub proof fn lemma_pkts_for(h: Seq<Ev>, ls: Seq<Life>, o: Map<int, int>, j: int, n: int)
    requires
        all_for(h, ls, o),
        0 <= j < ls.len(),
        0 <= n,
    ensures
        pkts_by(h, o, j, n) <= packets_for(h, ls[j], n as nat),
    decreases n,
{
    if 0 < n <= h.len() {
        lemma_pkts_for(h, ls, o, j, n - 1);
        reveal(all_for);
        if let Ev::Recv { bytes, .. } = h[n - 1] {
            lemma_packets_same(bytes, 0);
        }
    }
}

} // verus!
