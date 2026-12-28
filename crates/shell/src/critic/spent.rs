//! `spent::dgrams_unspent`, the clause of `accounts_proved` for a connection that must stop in silence (RFC 9001 §6.6, RFC 9000 §12.3):
//! `life_ok` asks no less, and `accounts_proved` refuses a datagram, a close too, that went after a key in use had sealed all it may.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::spent::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
use quic::codes::PN_MAX;
use quic::payload::PacketKind;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_act_silent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        act_ok(h, cfg, l, a, x),
        x is Sent,
    ensures
        unspent(h, cfg, l, a),
{
    hide(discarded);
    assert(!spent(h, cfg, l, a));
}

/// The clause asks nothing `life_ok` does not.
#[verifier::spinoff_prover]
pub proof fn lemma_life_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        dgrams_unspent(h, cfg, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) is Sent ==> unspent(h, cfg, l, l.acts.take(i))) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        if l.acts[i] is Sent {
            lemma_act_silent(h, cfg, l, l.acts.take(i), l.acts[i]);
        }
    }
}

/// A datagram, whatever it holds, after the Handshake key sealed all it may and before the handshake was complete.
pub proof fn lemma_worn_handshake_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Sent,
        sealed(ls[j].acts.take(i), PacketKind::Handshake, 0) >= conf_limit(),
        !space_done(h, cfg, ls[j], ls[j].acts.take(i), PacketKind::Handshake),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!dgrams_unspent(h, cfg, ls[j]));
}

/// One with no 1-RTT packet, when as many of those went as there are packet numbers.
pub proof fn lemma_numbers_out_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Sent,
        count_of(pkts(h, ls[j].acts.take(i)), PacketKind::OneRtt) >= PN_MAX,
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!dgrams_unspent(h, cfg, ls[j]));
}

/// MM-200 (fixed), which was too strict: TLS said that the handshake was complete, when the Handshake key had sealed all it may, and refused a later
/// message. The keys of both early spaces are gone for good, but the clause read TLS's state after the refusal and let nothing go, not even the
/// close for that message.
pub proof fn lemma_refused_later_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        tls(h, cfg, l, a).1.contains(tls::flight::SpecTlsEvent::Complete),
        count_of(pkts(h, a), PacketKind::OneRtt) < PN_MAX,
        !untold(h, a, PacketKind::OneRtt),
    ensures
        !spent(h, cfg, l, a),
{
}

/// While TLS has refused nothing, it said `Complete` exactly if it is complete now: the two readings of a finished handshake (`discarded`,
/// `space_done`) differ only after a refusal, and none said it before the client's first message was taken.
#[verifier::spinoff_prover]
pub proof fn lemma_over_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        tls(h, cfg, l, a).2 is None ==> (tls_over(h, cfg, l, a) <==> hs_complete(h, cfg, l, a)),
    decreases a.len(),
{
    hide(tls::server::spec_on_crypto);
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_over_is(h, cfg, l, b);
        if let Act::Tls { level, data, rand } = a.last() {
            let (s, ev, stop) = tls(h, cfg, l, b);
            if stop is None {
                let r = tls::server::spec_on_crypto(cfg.chains, l.tp, s, level, data, tls_rand(h, rand));
                quictls::qsg::hello::lemma_hello_order(cfg.chains, l.tp, s, level, data, tls_rand(h, rand));
                if let Ok(e) = r.1 {
                    lemma_said_more(ev, e);
                }
            }
        }
    }
}

proof fn lemma_said_more(a: Seq<tls::flight::SpecTlsEvent>, b: Seq<tls::flight::SpecTlsEvent>)
    ensures
        (a + b).contains(tls::flight::SpecTlsEvent::Complete) <==> a.contains(tls::flight::SpecTlsEvent::Complete) || !quictls::qsg::hello::no_complete(b, 0),
{
    let x = tls::flight::SpecTlsEvent::Complete;
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert((a + b)[i] == x);
    }
    if !quictls::qsg::hello::no_complete(b, 0) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Complete;
        assert((a + b)[a.len() + i] == x);
    }
    if (a + b).contains(x) && !a.contains(x) {
        let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == x;
        assert(i >= a.len());
        assert(b[i - a.len()] is Complete);
    }
}

/// The breach: 2^31 packets of the 1-RTT space went since the largest one acknowledged, and a datagram goes.
pub proof fn lemma_untold_sent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<quic::datagram::SpecOutPacket>, gens: Seq<nat>)
    requires
        sent_since_ack(h, a, PacketKind::OneRtt) >= vstd::arithmetic::power2::pow2(31),
    ensures
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    assert(!space_done(h, cfg, l, a, PacketKind::OneRtt));
    assert(spent(h, cfg, l, a));
}

} // verus!
