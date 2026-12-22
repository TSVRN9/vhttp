//! What the statement says of congestion control and the round trip on a client's new path (docs/areas, mastercheck):
//! RFC 9000 §9.4.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::cc_on_lost;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::MIN_CWND;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecRecord;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values
/// MM-35: the packet `x` validates `to`, and the window and the estimate for `to` stay as they were. So a server that does not
/// reset them passes; and one that does, as ours (`rec_step_validated`), is held to the old window and wakes by the old
/// round trip.
pub proof fn lemma_validation_resets_nothing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr)
    requires
        x matches Act::Opened { p, .. } && first_ack(p.frames) is None,
        !validated(h, a, to),
        validated(h, a.push(x), to),
    ensures
        cc(h, a.push(x), to) == cc(h, a, to),
        rtt(h, cfg, l, a.push(x), to) == rtt(h, cfg, l, a, to),
{
    assert(a.push(x).drop_last() =~= a);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# A sender can make exceptions for probe packets so that their loss
//# detection is independent and does not unduly cause the congestion
//# controller to reduce its sending rate.
/// MM-36, too strict: the loss of a packet with only PATH_CHALLENGE and PATH_RESPONSE halves the window. Ours makes the
/// exception (`path_datagram`: no congestion signal, no round-trip sample, no part in persistent congestion), so it sends more
/// than this window lets it.
pub proof fn lemma_probe_loss_counts(h: Seq<Ev>, a: Seq<Act>, to: Addr, y: Pkt, n: int)
    requires
        0 <= n < a.len(),
        a[n] matches Act::Sent { at, ps, .. } && ps.len() == 1 && probing(ps[0].frames) && y == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[0]),
        find_pkt(pkts(h, a), y.k, y.pn) == Some(y),
        y.to == to && y.counts,
        cc(h, a, to).recovery_start is None,
        cc(h, a, to).cwnd > MIN_CWND,
    ensures
        cc(h, a.push(Act::Lost { k: y.k, pn: y.pn }), to).cwnd < cc(h, a, to).cwnd,
        cc_on_lost(cc(h, a, to), SpecRecord { path_datagram: true, ..record_of(y) }, time_of(h, a)).cwnd == cc(h, a, to).cwnd,
{
    let x = Act::Lost { k: y.k, pn: y.pn };
    assert(a.push(x).drop_last() =~= a);
    lemma_epoch_zero(h, a, to);
}

/// The statement's controllers have one epoch.
proof fn lemma_epoch_zero(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    ensures
        cc(h, a, to).epoch == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_epoch_zero(h, a.drop_last(), to);
    }
}

/// Both, for `account::lemma_account_findings`.
pub proof fn lemma_path_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr, y: Pkt, n: int)
{
    if x is Opened && first_ack(x->Opened_p.frames) is None && !validated(h, a, to) && validated(h, a.push(x), to) {
        lemma_validation_resets_nothing(h, cfg, l, a, x, to);
    }
    if 0 <= n < a.len() && a[n] is Sent && a[n]->Sent_ps.len() == 1 && probing(a[n]->Sent_ps[0].frames) && y == pkt_of(
        ev_now(h[a[n]->Sent_at]),
        ev_peer(h[a[n]->Sent_at]),
        a[n]->Sent_ps[0],
    ) && find_pkt(pkts(h, a), y.k, y.pn) == Some(y) && y.to == to && y.counts && cc(h, a, to).recovery_start is None && cc(h, a, to).cwnd
        > MIN_CWND {
        lemma_probe_loss_counts(h, a, to, y, n);
    }
}

} // verus!
