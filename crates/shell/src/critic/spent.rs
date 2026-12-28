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

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# Prior to receiving an acknowledgment for a packet number space, the
//# full packet number MUST be included; it is not to be truncated, as
//# described below.
/// Refused as `spent`: a connection past its handshake with fewer than 2^32 1-RTT packets sent, 2^31 of them or more, none acknowledged.
/// Four bytes still hold its next number in full, so what it owes it owes.
pub proof fn lemma_unacked_numbers_left_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        discarded(h, cfg, l, a, PacketKind::Initial),
        discarded(h, cfg, l, a, PacketKind::Handshake),
        count_of(pkts(h, a), PacketKind::OneRtt) < PN_MAX,
        top_named(frames_in(h, a), PacketKind::OneRtt) is None,
        sent_since_ack(h, a, PacketKind::OneRtt) < 0x1_0000_0000,
    ensures
        !spent(h, cfg, l, a),
{
    hide(discarded);
    assert forall|k: PacketKind| !#[trigger] discarded(h, cfg, l, a, k) implies k is OneRtt by {}
}

} // verus!
