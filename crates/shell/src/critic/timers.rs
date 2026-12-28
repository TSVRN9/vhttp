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
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use tls::server::{spec_on_crypto, SpecServerHs};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// Before the handshake is confirmed the 1-RTT probe timer has no time.
#[verifier::spinoff_prover]
proof fn lemma_pto_unset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !hs_complete(h, cfg, l, a),
    ensures
        pto_at(h, cfg, l, a, PacketKind::OneRtt) is None,
{
}

/// A probe timeout is only at a time its timer has.
#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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
        burst(h, cfg, l, a, false) + ps_flight(ps) > BURST,
        probes(h, a) == 0,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// MM-50 (fixed), which was too strict: only a packet of the client's opened a new allowance. A loss detection timer that expired
/// does too, whether it declares a loss or a probe: `x`.
pub proof fn lemma_burst_never_over_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        x is Lost || x is Pto,
    ensures
        burst(h, cfg, l, a.push(x), false) == 0,
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
/// MM-197 (fixed), which was too strict: the client's Finished was read from bytes that waited, after the server had spent its allowance on
/// Handshake packets. Their keys and records go with it (RFC 9002 §6.4), so the next datagram, refused by the count before
/// it, is no part of that burst.
pub proof fn lemma_burst_past_discard_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, ps: Seq<SpecOutPacket>)
    requires
        completes(h, cfg, l, a.push(x)),
        burst(h, cfg, l, a, false) + ps_flight(ps) > BURST,
        ps_flight(ps) <= BURST,
    ensures
        burst(h, cfg, l, a.push(x), false) + ps_flight(ps) <= BURST,
        discarded(h, cfg, l, a.push(x), PacketKind::Handshake) && !discarded(h, cfg, l, a, PacketKind::Handshake),
{
    assert(a.push(x).drop_last() =~= a);
    reveal(completes);
}

/// No wider than that: any other act of TLS's leaves the burst as it was, so a server that sends past its limit after one is refused.
pub proof fn lemma_burst_by_tls_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        x is Tls && !completes(h, cfg, l, a.push(x)),
        burst(h, cfg, l, a, false) + ps_flight(ps) > BURST,
        some_count(h, at, ps),
        probes(h, a) == 0,
    ensures
        !sent_allowed(h, cfg, l, a.push(x), at, ps, gens),
{
    assert(a.push(x).drop_last() =~= a);
    assert(probes(h, a.push(x)) == 0);
    lemma_burst_unlimited_rejects(h, cfg, l, a.push(x), at, ps, gens);
}

/// One act more leaves TLS complete, or failed.
proof fn lemma_complete_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        hs_complete(h, cfg, l, a.drop_last()) || tls(h, cfg, l, a.drop_last()).0.phase is Failed,
    ensures
        hs_complete(h, cfg, l, a) || tls(h, cfg, l, a).0.phase is Failed,
{
    hide(spec_on_crypto);
    let x = a.last();
    if x is Tls {
        lemma_fed_after(cfg, l.tp, tls(h, cfg, l, a.drop_last()).0, x->Tls_level, x->Tls_data, tls_rand(h, x->Tls_rand));
    }
}

/// Once the handshake was complete TLS stays there, or fails for good.
proof fn lemma_complete_lasts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
    requires
        0 <= m <= a.len(),
        hs_complete(h, cfg, l, a.take(m)),
    ensures
        hs_complete(h, cfg, l, a) || tls(h, cfg, l, a).0.phase is Failed,
    decreases a.len() - m,
{
    if m == a.len() {
        assert(a.take(m) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(m) =~= a.take(m));
        lemma_complete_lasts(h, cfg, l, b, m);
        lemma_complete_on(h, cfg, l, a);
    }
}

/// What TLS is after a feed when it was complete, or had failed.
proof fn lemma_fed_after(cfg: SpecConfig, tp: Seq<u8>, s: SpecServerHs, level: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        s.phase is Complete || s.phase is Failed,
    ensures
        ({
            let z = spec_on_crypto(cfg.chains, tp, s, level, data, rand).0;
            z.phase is Failed || s.phase is Complete && z.phase is Complete
        }),
{
}

/// A connection opens a new allowance so once at most.
pub proof fn lemma_second_completion_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, n: int)
    requires
        0 <= m < n <= a.len(),
        completes(h, cfg, l, a.take(m)),
    ensures
        !completes(h, cfg, l, a.take(n)),
{
    reveal(completes);
    let b = a.take(n).drop_last();
    assert(b.take(m) =~= a.take(m));
    lemma_complete_lasts(h, cfg, l, b, m);
    if tls(h, cfg, l, b).0.phase is Failed {
        let x = a.take(n).last();
        if x is Tls {
            lemma_fed_after(cfg, l.tp, tls(h, cfg, l, b).0, x->Tls_level, x->Tls_data, tls_rand(h, x->Tls_rand));
        }
    }
}

} // verus!
