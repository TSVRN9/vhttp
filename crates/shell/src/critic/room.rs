//! `master::room_kept` is what `sent_allowed` asks of the count of packets under a key (D4), read over the whole life: a life that is
//! `life_ok` has it, so it adds nothing to the master theorem. A packet past what its key may seal is refused, and a 1-RTT packet when as
//! many went as there are packet numbers.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
use quic::codes::PN_MAX;
use quic::datagram::SpecOutPacket;
use quic::payload::PacketKind;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_packet_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
    ensures
        sealed(a, ps[j].kind, gens[j]) < conf_limit(),
{
    assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j));
}

#[verifier::spinoff_prover]
proof fn lemma_act_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        count_of(pkts(h, a), PacketKind::OneRtt) < PN_MAX,
{
    assert(!spent(h, cfg, l, a));
}

proof fn lemma_wired_sealed(h: Seq<Ev>, a: Seq<Act>, g: nat)
    ensures
        wired(h, a, g) <= sealed(a, PacketKind::OneRtt, g),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_wired_sealed(h, a.drop_last(), g);
    }
}

pub proof fn lemma_life_room(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        room_kept(h, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, gens } ==> room_for(h, l.acts.take(i), at, ps, gens)) by {
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            let a = l.acts.take(i);
            assert(act_ok(h, cfg, l, a, l.acts[i]));
            lemma_act_unspent(h, cfg, l, a, at, ps, gens);
            assert forall|j: int| 0 <= j < ps.len() implies sealed(a, (#[trigger] ps[j]).kind, gens[j]) < conf_limit() && wired(h, a, gens[j]) <= sealed(a, PacketKind::OneRtt, gens[j]) by {
                lemma_packet_room(h, cfg, l, a, at, ps, gens, j);
                lemma_wired_sealed(h, a, gens[j]);
            }
        }
    }
}

/// An Initial or Handshake packet more than its key may seal.
pub proof fn lemma_worn_key_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { ps, gens, .. } && 0 <= m < ps.len() && !(ps[m].kind is OneRtt) && sealed(ls[j].acts.take(i), ps[m].kind, gens[m]) >= conf_limit(),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let (at, ps, gens) = (ls[j].acts[i]->Sent_at, ls[j].acts[i]->Sent_ps, ls[j].acts[i]->Sent_gens);
    assert(!room_for(h, ls[j].acts.take(i), at, ps, gens)) by {
        assert(!(ps[m].kind is OneRtt));
    }
    assert(!room_kept(h, ls[j]));
}

/// A 1-RTT packet more than its key may seal, all sent.
pub proof fn lemma_worn_phase_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, gens } && 0 <= m < ps.len() && ps[m].kind is OneRtt && ev_data(h[at]).len() == quic::datagram::packets_len(ps)
            && wired(h, ls[j].acts.take(i), gens[m]) >= conf_limit(),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let (at, ps, gens) = (ls[j].acts[i]->Sent_at, ls[j].acts[i]->Sent_ps, ls[j].acts[i]->Sent_gens);
    assert(!room_for(h, ls[j].acts.take(i), at, ps, gens)) by {
        assert(ps[m].kind is OneRtt);
    }
    assert(!room_kept(h, ls[j]));
}

/// A 1-RTT packet when no packet number can be left.
pub proof fn lemma_no_number_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && ps[m].kind is OneRtt,
        count_of(pkts(h, ls[j].acts.take(i)), PacketKind::OneRtt) >= PN_MAX,
    ensures
        !accounts_proved(h, cfg, ls),
{
    let (at, ps, gens) = (ls[j].acts[i]->Sent_at, ls[j].acts[i]->Sent_ps, ls[j].acts[i]->Sent_gens);
    assert(!room_for(h, ls[j].acts.take(i), at, ps, gens)) by {
        assert(ps[m].kind is OneRtt);
    }
    assert(!room_kept(h, ls[j]));
}

} // verus!
