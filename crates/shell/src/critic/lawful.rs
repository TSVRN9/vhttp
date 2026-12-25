//! Histories of a lawful server that the statement refused until its clause was put right, and the breach that each clause still refuses
//! (docs/areas/cl-stmt.md; docs/rca/2026-12-25-count-of-another-moment.md). A lemma about a clause that was too strict is named after the rule it
//! refuses.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::api::recovery::BURST;
use quic::datagram::{SpecOutPacket, MAX_DATAGRAM};
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// Loss recovery
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// MM-140 (fixed), which was too strict: a burst that a probe's datagram brings to its limit lets the window grow. The clause left such a
/// datagram out of the burst, which the connection counts.
pub proof fn lemma_probe_no_burst_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, x: Act, k: PacketKind, pn: u64)
    requires
        x matches Act::Sent { ps, .. } && burst_most(h, b) + ps_flight(ps) + MAX_DATAGRAM > BURST,
        probes(h, b) > 0,
        find_pkt(pkts(h, b.push(x)), k, pn) matches Some(y) && uncounted(h, cfg, l, b.push(x), y),
        is_acked(b.push(x), k, pn),
    ensures
        burst(h, b.push(x), false) == burst(h, b, false),
        act_ok(h, cfg, l, b.push(x), Act::Counted { k, pn, grow: true }),
{
    let a = b.push(x);
    assert(a.drop_last() =~= b);
    crate::critic::rtt::lemma_paced_window_stays_rejects(h, cfg, l, a, k, pn);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//# If
//# no additional data can be sent, the server's PTO timer MUST NOT be
//# armed until datagrams have been received from the client because
//# packets sent on PTO count against the anti-amplification limit.
/// A probe timeout that expires while the amplification limit lets nothing go is refused of each act, as of the proved lives.
pub proof fn lemma_pto_no_room_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        !probe_let(h, cfg, l, a),
    ensures
        !act_ok(h, cfg, l, a, Act::Pto { k }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# For the purposes of
//# avoiding amplification prior to address validation, servers MUST
//# count all of the payload bytes received in datagrams that are
//# uniquely attributed to a single connection.
/// MM-141 (fixed), which was too strict: the limit has room for a probe by the bytes that count for it, though not by those of the datagrams
/// whose connection ID the client may use by now. The probe timeout may expire.
pub proof fn lemma_pto_told_ids_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        a.len() > 0 && !(a.last() is Gone),
        pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a),
        bytes_to(h, a, current_path(h, cfg, l, a)) >= 3 * bytes_from(h, cfg, l, turn_end(h, a), current_path(h, cfg, l, a)),
        bytes_to(h, a, current_path(h, cfg, l, a)) < 3 * bytes_for(h, l, turn_end(h, a), current_path(h, cfg, l, a)),
    ensures
        act_ok(h, cfg, l, a, Act::Pto { k }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# A sender establishes persistent congestion after the receipt of an
//# acknowledgment if two packets that are ack-eliciting are declared
//# lost, and:
/// MM-142 (fixed), which was too strict: one datagram brings two lots of losses, both declared before the first is judged. Act `n` counted
/// persistent congestion for the first; packet `j` is of the second, which the controller had not taken yet, and it is judged by itself.
pub proof fn lemma_persist_by_losses_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, n: int, i: int, j: int)
    requires
        0 <= n < a.len() && !(a.last() is Gone),
        a[n] == (Act::Persist { to }),
        persistent_loss(h, cfg, l, a, to, i, j),
        is_lost(a.take(n), pkts(h, a)[i].k, pkts(h, a)[i].pn) && is_lost(a.take(n), pkts(h, a)[j].k, pkts(h, a)[j].pn),
        is_counted(a, pkts(h, a)[i].k, pkts(h, a)[i].pn) && is_counted(a, pkts(h, a)[j].k, pkts(h, a)[j].pn),
        !is_counted(a.take(n), pkts(h, a)[j].k, pkts(h, a)[j].pn),
        forall|m: int| 0 <= m < a.len() && #[trigger] a[m] == (Act::Persist { to }) ==> m == n,
    ensures
        persisted(h, a, to, i, j),
        act_ok(h, cfg, l, a, Act::Persist { to }),
{
    assert(lasts_anew(h, cfg, l, a, to)) by {
        assert(persist_new(h, a, to, i, j));
    }
    lemma_persist_may(h, cfg, l, a, to);
}

proof fn lemma_persist_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Gone),
        lasts_anew(h, cfg, l, a, to),
    ensures
        act_ok(h, cfg, l, a, Act::Persist { to }),
{
    hide(lasts_anew);
}

/// Persistent congestion counted once more for packets that the controller had taken when it counted the last one is refused.
pub proof fn lemma_persist_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, n: int)
    requires
        0 <= n < a.len(),
        a[n] == (Act::Persist { to }),
        forall|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) ==> {
            &&& is_counted(a, pkts(h, a)[i].k, pkts(h, a)[i].pn) ==> is_counted(a.take(n), pkts(h, a)[i].k, pkts(h, a)[i].pn)
            &&& is_counted(a, pkts(h, a)[j].k, pkts(h, a)[j].pn) ==> is_counted(a.take(n), pkts(h, a)[j].k, pkts(h, a)[j].pn)
        },
    ensures
        !act_ok(h, cfg, l, a, Act::Persist { to }),
{
    assert forall|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) implies !persist_new(h, a, to, i, j) by {
        assert(a[n] == (Act::Persist { to }));
    }
}

} // verus!
