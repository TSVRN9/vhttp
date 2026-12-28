//! `spent::dgrams_unspent`, the clause of `accounts_proved` for a connection that must stop in silence (RFC 9001 §6.6, RFC 9000 §12.3):
//! `life_ok` asks no less, and `accounts_proved` refuses a datagram, a close too, that went after a key in use had sealed all it may.
//! And `master::past_four_bytes`, once no size tells the next packet number (RFC 9000 §17.1): after an acknowledgment 2^31 - 1 packets are
//! too many, before one 2^32 are, and 2^31 are not.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::spent::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
use quic::codes::PN_MAX;
use quic::datagram::SpecOutPacket;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

proof fn lemma_act_silent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        act_ok(h, cfg, l, a, x),
        x is Sent,
    ensures
        !spent(h, cfg, l, a),
{
    hide(spent);
}

proof fn lemma_sized(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        !spent(h, cfg, l, a),
    ensures
        size_left(h, cfg, l, a, ps),
{
    hide(discarded);
    reveal(size_left);
    assert forall|k: PacketKind| #[trigger] past_four_bytes(h, a, k) implies space_done(h, cfg, l, a, k) || late_ack(h, a, ps, k) by {
        assert(discarded(h, cfg, l, a, k));
    }
}

proof fn lemma_not_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !spent(h, cfg, l, a),
    ensures
        unspent(h, cfg, l, a),
{
    hide(discarded);
}

proof fn lemma_life_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        life_ok(h, cfg, l),
        0 <= i < l.acts.len(),
    ensures
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
{
    hide(act_ok);
}

/// The clause asks nothing `life_ok` does not.
pub proof fn lemma_life_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        dgrams_unspent(h, cfg, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> unspent(h, cfg, l, l.acts.take(i))
        && size_left(h, cfg, l, l.acts.take(i), ps)) by {
        lemma_life_act(h, cfg, l, i);
        if let Act::Sent { ps, .. } = l.acts[i] {
            lemma_act_silent(h, cfg, l, l.acts.take(i), l.acts[i]);
            lemma_not_spent(h, cfg, l, l.acts.take(i));
            lemma_sized(h, cfg, l, l.acts.take(i), ps);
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

proof fn lemma_sizeless_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: PacketKind)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Sent,
        past_four_bytes(h, ls[j].acts.take(i), k),
        !space_done(h, cfg, ls[j], ls[j].acts.take(i), k),
        !late_ack(h, ls[j].acts.take(i), ls[j].acts[i]->Sent_ps, k),
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(size_left);
    assert(!size_left(h, cfg, ls[j], ls[j].acts.take(i), ls[j].acts[i]->Sent_ps));
    assert(!dgrams_unspent(h, cfg, ls[j]));
}

/// A datagram that is no close, when 2^31 - 1 packets of a space in use went since the largest one an ACK frame received names.
pub proof fn lemma_sizeless_acked_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: PacketKind)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Sent { ps, .. } && !only_closes(ps),
        !space_done(h, cfg, ls[j], ls[j].acts.take(i), k),
        top_named(frames_in(h, ls[j].acts.take(i)), k) is Some,
        sent_since_ack(h, ls[j].acts.take(i), k) == pow2(31) - 1,
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_sizeless_rejects(h, cfg, ls, j, i, k);
}

/// Any datagram, a close too, when 2^32 packets of a space in use went and no ACK frame for it came.
pub proof fn lemma_sizeless_unacked_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: PacketKind)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] is Sent,
        !space_done(h, cfg, ls[j], ls[j].acts.take(i), k),
        top_named(frames_in(h, ls[j].acts.take(i)), k) is None,
        count_of(pkts(h, ls[j].acts.take(i)), k) == pow2(32),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_sizeless_rejects(h, cfg, ls, j, i, k);
}

/// `count_of` is the length of the list it counts.
proof fn lemma_count_filter(xs: Seq<Pkt>, k: PacketKind, f: spec_fn(Pkt) -> bool)
    requires
        forall|x: Pkt| #[trigger] f(x) == (x.k == k),
    ensures
        xs.filter(f).len() == count_of(xs, k),
        count_of(xs, k) <= xs.len(),
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        lemma_count_filter(xs.drop_last(), k, f);
    }
}

/// Of few packets each number is told in four bytes.
pub proof fn lemma_few_told(h: Seq<Ev>, a: Seq<Act>)
    requires
        pkts(h, a).len() <= 1000,
    ensures
        forall|k: PacketKind| !#[trigger] past_four_bytes(h, a, k),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert forall|k: PacketKind| !#[trigger] past_four_bytes(h, a, k) by {
        pkts(h, a).lemma_filter_len(|x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn));
        lemma_count_filter(pkts(h, a), k, |x: Pkt| x.k == k);
    }
}

proof fn lemma_untold_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: PacketKind)
    requires
        x is Sent,
        !discarded(h, cfg, l, a, k),
        past_four_bytes(h, a, k),
    ensures
        !act_ok(h, cfg, l, a, x),
{
    assert(spent(h, cfg, l, a));
}

/// A datagram, a close too, when an ACK frame came for a space in use and 2^31 - 1 packets of it went since the largest one acknowledged.
pub proof fn lemma_half_range_since_ack_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: PacketKind)
    requires
        x is Sent,
        !discarded(h, cfg, l, a, k),
        top_named(frames_in(h, a), k) is Some,
        sent_since_ack(h, a, k) == pow2(31) - 1,
    ensures
        !act_ok(h, cfg, l, a, x),
{
    lemma_untold_rejects(h, cfg, l, a, x, k);
}

/// One when none came and 2^32 packets went: the next number is not whole in four bytes.
pub proof fn lemma_whole_range_unacked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: PacketKind)
    requires
        x is Sent,
        !discarded(h, cfg, l, a, k),
        top_named(frames_in(h, a), k) is None,
        count_of(pkts(h, a), k) == pow2(32),
    ensures
        !act_ok(h, cfg, l, a, x),
{
    lemma_untold_rejects(h, cfg, l, a, x, k);
}

/// The clause as it was held a space to half that before any acknowledgment too. §17.1 has that rule from the first one on, and before it the
/// whole number, which four bytes tell of the 2^31st packet and up to the 2^32nd.
pub proof fn lemma_half_range_unacked_rejects(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    requires
        top_named(frames_in(h, a), k) is None,
        pow2(31) - 1 <= count_of(pkts(h, a), k) < pow2(32),
    ensures
        sent_since_ack(h, a, k) + 1 >= pow2(31),
        !past_four_bytes(h, a, k),
{
    lemma_count_filter(pkts(h, a), k, |x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn));
}

} // verus!
