//! What the statement says of the probe timeout and of bursts (docs/areas, mastercheck): RFC 9002 §6.2 and §7.7.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_base, BURST};
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// Before the handshake is confirmed the 1-RTT probe timer has no time.
proof fn lemma_pto_unset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !hs_complete(h, cfg, l, a),
    ensures
        pto_at(h, cfg, l, a, PacketKind::OneRtt) is None,
{
}

/// A probe timeout is only at a time its timer has.
proof fn lemma_pto_timed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        act_ok(h, cfg, l, a, Act::Pto { k }),
    ensures
        pto_at(h, cfg, l, a, k) is Some,
{
    hide(pto_at);
    let x = Act::Pto { k };
    assert(match x {
        Act::Pto { k: j } => pto_at(h, cfg, l, a, j) is Some,
        _ => true,
    });
}

/// MM-24 (fixed): the 1-RTT probe timeout expires before the handshake is confirmed (RFC 9002 §6.2.1).
pub proof fn lemma_pto_unconfirmed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !hs_complete(h, cfg, l, a),
    ensures
        !act_ok(h, cfg, l, a, Act::Pto { k: PacketKind::OneRtt }),
{
    hide(act_ok);
    hide(pto_at);
    lemma_pto_unset(h, cfg, l, a);
    if act_ok(h, cfg, l, a, Act::Pto { k: PacketKind::OneRtt }) {
        lemma_pto_timed(h, cfg, l, a, PacketKind::OneRtt);
    }
}

/// MM-25 (fixed): a probe timeout expires while a packet waits for its loss time (§6.2.1).
pub proof fn lemma_pto_beside_loss_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, t: int)
    requires
        lost_at(h, cfg, l, a, t),
    ensures
        !act_ok(h, cfg, l, a, Act::Pto { k }),
{
}

/// A time the clock cannot read is no loss time (`rfc_loss_time`): no timer stands there that would bar the probe timeout.
pub proof fn lemma_loss_time_unread_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        t >= u64::MAX,
    ensures
        !lost_at(h, cfg, l, a, t),
{
}

/// MM-26 (fixed), which was too strict: the packet `x` has keys discarded, and no backoff outlives them (§6.2.2).
pub proof fn lemma_backoff_outlives_keys_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, j: PacketKind, k: PacketKind)
    requires
        !discarded(h, cfg, l, a, j),
        discarded(h, cfg, l, a.push(x), j),
    ensures
        pto_count(h, cfg, l, a.push(x)) == 0,
{
    assert(a.push(x).drop_last() =~= a);
}

/// MM-27 (fixed), which was too strict: the timeout goes by the current path's estimate, wherever the last packet went (A.8).
pub proof fn lemma_pto_of_old_path_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Pkt, k: PacketKind, t: int)
    requires
        last_eliciting(h, cfg, l, a, pkts(h, a), k) == Some(y),
        t != y.time + rtt_base(rtt(h, cfg, l, a, current_path(h, cfg, l, a)), their_mad(tls(h, cfg, l, a).1), k) * pow2(pto_count(h, cfg, l, a)),
    ensures
        pto_at(h, cfg, l, a, k) != Some(t),
{
}

/// Of a datagram that counts as in flight.
pub open spec fn some_count(h: Seq<Ev>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i])).counts
}

/// MM-28 (fixed): a burst goes past its limit (§7.7).
pub proof fn lemma_burst_unlimited_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        some_count(h, at, ps),
        burst(h, cfg, l, a) + ps_flight(ps) > BURST,
        probes(h, a) == 0,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// MM-50 (fixed), which was too strict: only a packet of the client's opened a new allowance. A loss detection timer that expired
/// does too, whether it declares a loss or a probe: `x`, if nothing left at this clock read yet.
pub proof fn lemma_burst_never_over_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        x is Lost || x is Pto,
        !flew_now(a),
    ensures
        burst(h, cfg, l, a.push(x)) == 0,
{
    assert(a.push(x).drop_last() =~= a);
}

/// `y` neither lets time pass nor hears the client.
pub open spec fn no_news(y: Act) -> bool {
    !(y is Tick) && !(y is Opened) && !(y is Tls)
}

proof fn lemma_burst_goes_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        flew_now(a),
        forall|i: int| 0 <= i < ys.len() ==> no_news(#[trigger] ys[i]),
    ensures
        flew_now(a + ys),
        burst(h, cfg, l, a + ys) >= burst(h, cfg, l, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert(no_news(ys[ys.len() - 1]));
        assert forall|i: int| 0 <= i < zs.len() implies no_news(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_burst_goes_on(h, cfg, l, a, zs);
        assert((a + ys).drop_last() =~= a + zs);
    }
}

/// MM-196 (fixed): a datagram that spends the burst limit leaves, then packets are declared lost (or probe timeouts expire) one at a time, and
/// after each the limit was whole again. Whatever `ys` declares, the next datagram is refused.
pub proof fn lemma_burst_by_each_loss_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        flew_now(a),
        forall|i: int| 0 <= i < ys.len() ==> no_news(#[trigger] ys[i]),
        some_count(h, at, ps),
        burst(h, cfg, l, a) + ps_flight(ps) > BURST,
        probes(h, a + ys) == 0,
    ensures
        !sent_allowed(h, cfg, l, a + ys, at, ps, gens),
{
    lemma_burst_goes_on(h, cfg, l, a, ys);
}

} // verus!
