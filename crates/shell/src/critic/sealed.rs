//! `master::dgrams_sealed` is what `sent_allowed` asks of a datagram's bytes, read over the whole life: a life that is `life_ok` has it, so
//! it adds nothing to the master theorem. A datagram with another byte is refused, so is one that leaves out a packet its act names
//! (docs/rca/2026-12-24-logged-not-sent.md), and so is one sealed under keys the client cannot have.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::payload::PacketKind;

verus! {

/// What `packet_allowed` says of packet `j`'s keys.
#[verifier::spinoff_prover]
proof fn lemma_packet_keyed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
    ensures
        keys_of(h, cfg, l, a, ps[j].kind, gens[j]) is Some,
        !discarded(h, cfg, l, a, ps[j].kind),
        gen_ok(h, cfg, l, a, ps[j], gens[j]),
{
    hide(gen_ok);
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

/// What `packet_allowed` asks of a generation has what `gens_led` does: an acknowledged packet was sent.
#[verifier::spinoff_prover]
proof fn lemma_acked_led(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecOutPacket, g: nat)
    requires
        shaped(a),
        gen_ok(h, cfg, l, a, p, g),
    ensures
        gen_led(h, cfg, l, a, p, g),
{
    hide(authentic);
    hide(hs_complete);
    let n = gen_used(a);
    if gen_acked(h, a, n) {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[i]->Sent_gens[j] == n && ack_got(
                h, a, PacketKind::OneRtt, a[i]->Sent_ps[j].pn);
        assert(has_gen(a[i], n));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_all_led(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        shaped(a),
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        gens_led(h, cfg, l, a, ps, gens),
{
    lemma_act_shaped(h, cfg, l, a, at, ps, gens);
    assert forall|j: int| 0 <= j < ps.len() implies gen_led(h, cfg, l, a, #[trigger] ps[j], gens[j]) by {
        lemma_packet_keyed(h, cfg, l, a, at, ps, gens, j);
        lemma_acked_led(h, cfg, l, a, ps[j], gens[j]);
    }
}

/// `packet_allowed` asks of a datagram's last packet that no 1-RTT packet is before it.
#[verifier::spinoff_prover]
proof fn lemma_act_shaped(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        shape_ok(ps, gens),
{
    assert(ps.len() > 0);
    let j = ps.len() - 1;
    assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j));
}

#[verifier::spinoff_prover]
proof fn lemma_act_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        shaped(a),
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        sealed_ok(h, cfg, l, a, at, ps, gens),
{
    lemma_bytes_sealed(h, cfg, l, a, at, ps, gens);
    lemma_all_led(h, cfg, l, a, at, ps, gens);
    assert forall|j: int| 0 <= j < ps.len() implies keys_of(h, cfg, l, a, (#[trigger] ps[j]).kind, gens[j]) is Some by {
        lemma_packet_keyed(h, cfg, l, a, at, ps, gens, j);
    }
    assert forall|j: int| 0 <= j < ps.len() implies keys_in_use(h, cfg, l, a, (#[trigger] ps[j]).kind, ps) by {
        lemma_packet_keyed(h, cfg, l, a, at, ps, gens, j);
        lemma_kept_in_use(h, cfg, l, a, ps[j].kind, ps);
    }
}

proof fn lemma_kept_in_use(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, ps: Seq<SpecOutPacket>)
    requires
        !discarded(h, cfg, l, a, k),
    ensures
        keys_in_use(h, cfg, l, a, k, ps),
{
}

/// A life that is `life_ok` has its datagrams sealed.
pub proof fn lemma_life_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        dgrams_sealed(h, cfg, l),
{
    hide(act_ok);
    assert(shaped(l.acts)) by {
        assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, gens, .. } ==> shape_ok(ps, gens)) by {
            if let Act::Sent { at, ps, gens } = l.acts[i] {
                assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
                lemma_act_shaped(h, cfg, l, l.acts.take(i), at, ps, gens);
            }
        }
    }
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, gens } ==> sealed_ok(h, cfg, l, l.acts.take(i), at, ps, gens)) by {
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
            assert(shaped(l.acts.take(i)));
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

/// A datagram with other bytes than its packets protect to: another byte, a packet left out, or none at all.
pub proof fn lemma_other_bytes_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, gens } && ev_data(h[at]) != wire(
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
        ls[j].acts[i] matches Act::Sent { at, ps, gens } && 0 <= m < ps.len() && keys_of(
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

/// A Handshake packet after the handshake is complete (RFC 9001 §4.9.2), whatever it carries: also a close.
pub proof fn lemma_late_handshake_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, .. } && 0 <= m < ps.len() && ps[m].kind is Handshake
            && hs_complete(h, cfg, ls[j], ls[j].acts.take(i)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(discarded(h, cfg, ls[j], ls[j].acts.take(i), PacketKind::Handshake));
    assert(!dgrams_sealed(h, cfg, ls[j]));
}

/// An Initial packet with anything but a close after a Handshake packet was opened (RFC 9001 §4.9.1).
pub proof fn lemma_late_initial_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int, x: int, y: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, .. } && 0 <= m < ps.len() && ps[m].kind is Initial && 0
            <= x < ps.len() && 0 <= y < ps[x].frames.len() && !(ps[x].frames[y] is ConnectionClose),
        discarded(h, cfg, ls[j], ls[j].acts.take(i), PacketKind::Initial),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!dgrams_sealed(h, cfg, ls[j]));
}

/// An Initial packet, also a close, once a datagram was taken up after the one with the Handshake packet: acts `p` and `q` before it.
pub proof fn lemma_later_initial_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int, p: int, q: int)
    requires
        0 <= j < ls.len(),
        0 <= p < q < i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, .. } && 0 <= m < ps.len() && ps[m].kind is Initial,
        ls[j].acts[p] matches Act::Opened { p: x, .. } && x.kind is Handshake,
        ls[j].acts[q] matches Act::Opened { seen, .. } && seen > p,
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(i);
    assert(a[p] == ls[j].acts[p] && a[q] == ls[j].acts[q]);
    assert(discarded(h, cfg, ls[j], a, PacketKind::Initial));
    assert(!hs_last(a));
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

/// A datagram with no packet, or one with something behind a 1-RTT packet (RFC 9000 §12.2), a close or not.
pub proof fn lemma_shapeless_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { ps, .. } && (ps.len() == 0 || 0 <= m < ps.len() - 1 && ps[m].kind is OneRtt),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if dgrams_sealed(h, cfg, ls[j]) {
        assert(sealed_ok(h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i]->Sent_at, ls[j].acts[i]->Sent_ps, ls[j].acts[i]->Sent_gens));
    }
}

/// Packet `m` of datagram `i` of a life whose datagrams are sealed, one that holds more than a close.
#[verifier::spinoff_prover]
proof fn lemma_sealed_led(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int, m: int, x: int, y: int)
    requires
        dgrams_sealed(h, cfg, l),
        0 <= i < l.acts.len(),
        l.acts[i] matches Act::Sent { at, ps, gens } && 0 <= m < ps.len() && 0 <= x < ps.len() && 0 <= y
            < ps[x].frames.len() && !(ps[x].frames[y] is ConnectionClose),
    ensures
        gen_led(h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[m], l.acts[i]->Sent_gens[m]),
{
    hide(keys_of);
    hide(keys_in_use);
    hide(wire);
    hide(gen_led);
    if let Act::Sent { at, ps, gens } = l.acts[i] {
        assert(gens_led(h, cfg, l, l.acts.take(i), ps, gens));
    }
}

/// A 1-RTT packet under keys older than the last used, or two generations on (RFC 9001 §6.1, §6.4).
pub proof fn lemma_other_generation_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int, x: int, y: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, gens } && 0 <= m < ps.len() && ps[m].kind is OneRtt && 0
            <= x < ps.len() && 0 <= y < ps[x].frames.len() && !(ps[x].frames[y] is ConnectionClose) && (gens[m] < gen_used(ls[j].acts.take(i))
            || gens[m] > gen_used(ls[j].acts.take(i)) + 1),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if dgrams_sealed(h, cfg, ls[j]) {
        lemma_sealed_led(h, cfg, ls[j], i, m, x, y);
    }
}

/// An update of ours before the handshake is complete, or with nothing sent since the last one, when the client began none (RFC 9001 §6.1).
pub proof fn lemma_early_update_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int, x: int, y: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { at, ps, gens } && 0 <= m < ps.len() && ps[m].kind is OneRtt && 0
            <= x < ps.len() && 0 <= y < ps[x].frames.len() && !(ps[x].frames[y] is ConnectionClose) && gens[m] == gen_used(ls[j].acts.take(i)) + 1
            && (forall|b: int, off: nat, seen: nat| !#[trigger] authentic(h, cfg, ls[j], ls[j].acts.take(i), b, off, seen, gens[m])),
        !hs_complete(h, cfg, ls[j], ls[j].acts.take(i)) || forall|k: int| 0 <= k < i && (#[trigger] ls[j].acts.take(i)[k]) is Sent ==> !has_gen(
            ls[j].acts.take(i)[k],
            gen_used(ls[j].acts.take(i)),
        ),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if dgrams_sealed(h, cfg, ls[j]) {
        lemma_sealed_led(h, cfg, ls[j], i, m, x, y);
    }
}

} // verus!
