//! What a probe timeout lets past the congestion window once a packet was acknowledged (`master::past_window`, RFC 9002 §6.2.4, §7; MM-198,
//! docs/rca/2026-12-28-probe-allowance-outlived-the-ack.md): the breach refused, and the probe that is still owed let through.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::loss_delay_spec;
use quic::datagram::SpecOutPacket;
use quic::payload::PacketKind;

verus! {

/// `ps`, sent at `h[at]` after `a`, has a packet in flight and does not fit the congestion window of its path.
pub open spec fn over_window(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    &&& exists|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i])).counts
    &&& flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ps_flight(ps) > cc(h, a, ev_peer(h[at])).cwnd
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// MM-198 (fixed): the probe timeout of `k` expired (the end of `b`), its probe `x` left, and the client acknowledged a packet (`y`). The second
/// datagram that the timeout had allowed was still allowed, whenever it came: `ps`, any data, went past the window.
pub proof fn lemma_probe_kept_past_ack_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, x: Act, o: Act, y: Act, k: PacketKind, at: int,
    ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        b.len() > 0 && b.last() == (Act::Pto { k }),
        // no other space waits
        forall|j: PacketKind| j != k ==> !#[trigger] waits_probe(h, b, j),
        x matches Act::Sent { ps, .. } && probed_in(ps, k),
        o is Opened && y is Acked,
        over_window(h, cfg, l, b.push(x).push(o).push(y), at, ps),
    ensures
        probes(h, b.push(x)) == 1,
        probes(h, b.push(x).push(o).push(y)) == 0,
        !sent_allowed(h, cfg, l, b.push(x).push(o).push(y), at, ps, gens),
{
    let c = b.push(x);
    let d = c.push(o);
    let a = d.push(y);
    assert(c.drop_last() =~= b && d.drop_last() =~= c && a.drop_last() =~= d);
    assert(can_probe(x->Sent_ps));
    assert(probes(h, b) == 2);
    assert forall|j: PacketKind| !#[trigger] waits_probe(h, a, j) by {
        assert(!waits_probe(h, c, j)) by {
            if j != k {
                assert(!waits_probe(h, b, j));
            }
        }
        assert(!waits_probe(h, d, j));
    }
    assert(probes_waiting(h, a) == 0) by {
        reveal(probes_waiting);
    }
    assert(probes(h, c) == 1 && probes(h, d) == 1);
}

/// The same, while another space still waits: the allowance held for its probe carries nothing but that.
pub proof fn lemma_probe_of_another_space_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        acked_since(a),
        forall|k: PacketKind| #[trigger] unprobed(h, cfg, l, a, k) && !discarded(h, cfg, l, a, k) ==> !probed_in(ps, k),
        over_window(h, cfg, l, a, at, ps),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A space that waits for its probe by `unprobed`, its keys not discarded, does so by the acts alone.
proof fn lemma_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        a.len() > 0 && a.last() == (Act::Pto { k }),
    ensures
        waits_probe(h, a, k) && unprobed(h, cfg, l, a, k),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# When a PTO timer expires, a sender MUST send at least one ack-
//# eliciting packet in the packet number space as a probe.
/// The lawful neighbour: the timeout of `k` expired, and before its probe could leave a packet came (`o`) that acknowledged one (`y`). The MUST has
/// no exception for that, so the probe of `k`, `ps`, still goes, whatever the window.
pub proof fn lemma_owed_probe_after_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, o: Act, y: Act, k: PacketKind, ps: Seq<SpecOutPacket>)
    requires
        b.len() > 0 && b.last() == (Act::Pto { k }),
        o matches Act::Opened { p, .. } && p.kind == k,
        y is Acked,
        !discarded(h, cfg, l, b.push(o).push(y), k),
        probed_in(ps, k),
    ensures
        past_window(h, cfg, l, b.push(o).push(y), ps),
{
    let c = b.push(o);
    let a = c.push(y);
    assert(c.drop_last() =~= b && a.drop_last() =~= c);
    lemma_waits(h, cfg, l, b, k);
    assert(waits_probe(h, c, k) && unprobed(h, cfg, l, c, k));
    assert(waits_probe(h, a, k) && unprobed(h, cfg, l, a, k));
    assert(probes(h, b) == 2);
    assert(probes(h, c) == 2);
    assert(probes_waiting(h, a) >= 1) by {
        reveal(probes_waiting);
    }
    assert(probes(h, a) >= 1);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# Alternatively, instead of sending an ack-eliciting packet, the sender
//# MAY mark any packets still in flight as lost.
/// Open (row rec-mark-lost): the timeout of `k` expired and a packet was marked lost in its probe's place (`y`). The probe is owed all the same
/// (`Duty::Probe`), and may still go past the window.
pub proof fn lemma_marked_lost_still_owes(h: Seq<Ev>, b: Seq<Act>, y: Act, k: PacketKind)
    requires
        b.len() > 0 && b.last() == (Act::Pto { k }),
        y is Lost,
    ensures
        owes_probe(b.push(y), k),
        probes(h, b.push(y)) == 2,
{
    assert(b.push(y).drop_last() =~= b);
    assert(owes_probe(b, k) && probes(h, b) == 2);
}

/// Open (row rec-mark-lost): a packet in flight for its padding alone (RFC 9002 §2) may not be marked lost in a probe's place, though §6.2.4
/// says "any packets still in flight".
pub proof fn lemma_padded_not_marked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, x: Pkt)
    requires
        find_pkt(pkts(h, a), k, pn) == Some(x) && x.counts && !x.eliciting,
        fated(h, cfg, l, a, x) is None,
        !overtaken(x, top_named(frames_in(h, a), k), time_of(h, a), loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a)))),
    ensures
        !lost_ok(h, cfg, l, a, k, pn),
{
}

} // verus!
