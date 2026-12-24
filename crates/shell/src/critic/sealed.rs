//! `master::dgrams_sealed` is what `sent_allowed` asks of a datagram's bytes, read over the whole life, of a datagram that is as long as its
//! packets: a life that is `life_ok` has it, so it adds nothing to the master theorem (docs/rca/2026-12-24-logged-not-sent.md). A datagram with another
//! byte is refused, and so is one sealed under keys the client cannot have.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::packets_len;
use quic::datagram::SpecOutPacket;

verus! {

/// What `packet_allowed` says of packet `j`'s keys.
#[verifier::spinoff_prover]
proof fn lemma_packet_keyed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
    ensures
        keys_of(h, cfg, l, a, ps[j].kind, gens[j]) is Some,
{
    assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j));
}

#[verifier::spinoff_prover]
proof fn lemma_bytes_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        gens.len() == ps.len() && ev_data(h[at]) == wire(h, cfg, l, a, ps, gens),
{
}

proof fn lemma_act_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        sealed_ok(h, cfg, l, a, at, ps, gens),
{
    hide(act_ok);
    lemma_bytes_sealed(h, cfg, l, a, at, ps, gens);
    assert forall|j: int| 0 <= j < ps.len() implies keys_of(h, cfg, l, a, (#[trigger] ps[j]).kind, gens[j]) is Some by {
        lemma_packet_keyed(h, cfg, l, a, at, ps, gens, j);
    }
}

/// A life that is `life_ok` has its datagrams sealed.
pub proof fn lemma_life_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        dgrams_sealed(h, cfg, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, gens } ==> sealed_ok(h, cfg, l, l.acts.take(i), at, ps, gens)) by {
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
            lemma_act_sealed(h, cfg, l, l.acts.take(i), at, ps, gens);
        }
    }
}

/// What `dgrams_sealed` refuses, `life_ok` refuses.
pub proof fn lemma_unsealed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        !dgrams_sealed(h, cfg, l),
    ensures
        !life_ok(h, cfg, l),
{
    hide(life_ok);
    if life_ok(h, cfg, l) {
        lemma_life_sealed(h, cfg, l);
    }
}

/// A datagram of the packets' length with other bytes than they protect to.
pub proof fn lemma_other_bytes_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, gens } && ev_data(h[at]).len() == packets_len(ps) && ev_data(h[at]) != wire(
            h,
            cfg,
            ls[j],
            ls[j].acts.take(i),
            ps,
            gens,
        ),
    ensures
        !accounts_proved(h, cfg, ls),
{
    hide(wire);
    assert(!dgrams_sealed(h, cfg, ls[j]));
}

/// A datagram with a packet of a level for which the handshake gave no keys yet.
pub proof fn lemma_keyless_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, gens } && ev_data(h[at]).len() == packets_len(ps) && 0 <= m < ps.len() && keys_of(
            h,
            cfg,
            ls[j],
            ls[j].acts.take(i),
            ps[m].kind,
            gens[m],
        ) is None,
    ensures
        !accounts_proved(h, cfg, ls),
{
    hide(keys_of);
    assert(!dgrams_sealed(h, cfg, ls[j]));
}

/// An act that leaves a packet's generation out.
pub proof fn lemma_no_generation_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { ps, gens, .. } && gens.len() != ps.len(),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!dgrams_sealed(h, cfg, ls[j]));
}

} // verus!
