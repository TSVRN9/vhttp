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
