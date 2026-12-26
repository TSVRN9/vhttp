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

} // verus!
