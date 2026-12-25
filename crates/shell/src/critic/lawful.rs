//! Histories of a lawful server that the statement refused until its clause was put right, and the breach that each clause still refuses
//! (docs/areas/cl-stmt.md; docs/rca/2026-12-25-count-of-another-moment.md). A lemma about a clause that was too strict is named after the rule it
//! refuses.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::ack::SpecAck;
use quic::api::recovery::BURST;
use quic::datagram::{SpecOutPacket, MAX_DATAGRAM};
use quic::frame::SpecFrame;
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
    assert(probe_let(h, cfg, l, a));
    lemma_pto_may(h, cfg, l, a, k);
}

proof fn lemma_pto_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        a.len() > 0 && !(a.last() is Gone),
        pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a),
        probe_let(h, cfg, l, a),
    ensures
        act_ok(h, cfg, l, a, Act::Pto { k }),
{
    hide(pto_at);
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

/// Frames that are no news leave the number to wait by.
proof fn lemma_waited_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, m: int)
    requires
        0 <= n <= m,
        forall|i: int| n <= i < m ==> !#[trigger] news(h, cfg, l, q, o, i),
    ensures
        waited(h, cfg, l, q, o, m) == waited(h, cfg, l, q, o, n),
    decreases m - n,
{
    if n < m {
        assert(!news(h, cfg, l, q, o, m - 1));
        lemma_waited_stays(h, cfg, l, q, o, n, m - 1);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# If packets sent prior to the largest acknowledged packet cannot yet
//# be declared lost, then a timer SHOULD be set for the remaining time.
/// MM-143 (fixed), which was too strict: an ACK frame that is no news, after one that was, does not move the number that the loss timer waits
/// by, though it names a larger one: a packet of ours that is not ack-eliciting, say. RFC 9002 A.7 does nothing with it.
pub proof fn lemma_old_ack_waited_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, x: SpecAck, y: SpecAck)
    requires
        o is Opened && o->Opened_p.frames.len() == 2,
        o->Opened_p.frames[0] == SpecFrame::Ack(x) && o->Opened_p.frames[1] == SpecFrame::Ack(y),
        x.largest < y.largest,
        news(h, cfg, l, q, o, 0) && !news(h, cfg, l, q, o, 1),
        top_named(frames_in(h, q), o->Opened_p.kind) is None,
    ensures
        loss_wait(h, cfg, l, q.push(o), o->Opened_p.kind) matches Some((m, _)) && m == x.largest,
{
    let p = o->Opened_p;
    let a = q.push(o);
    assert(a.drop_last() =~= q);
    assert(has_news(h, cfg, l, a, p.kind));
    lemma_waited_stays(h, cfg, l, q, o, 1, 2);
    let fs = frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(1));
    assert(fs.len() == 1 && fs.last().f == SpecFrame::Ack(x) && fs.last().k == p.kind);
    assert(top_named(fs.drop_last(), p.kind) is None);
    assert(waited(h, cfg, l, q, o, 1) == Some(x.largest));
}

/// The breach: an ACK frame that is news names a number above packet `i`, which is in flight, and whatever comes after it is no news. The loss
/// timer is set, and a probe timeout is refused.
pub proof fn lemma_pto_beside_news_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, y: SpecAck, i: int, k: PacketKind)
    requires
        o is Opened && 0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(y) && news(h, cfg, l, q, o, n),
        forall|m: int| n < m < o->Opened_p.frames.len() ==> !#[trigger] news(h, cfg, l, q, o, m),
        0 <= i < pkts(h, q.push(o)).len(),
        pkts(h, q.push(o))[i].counts && outstanding(h, cfg, l, q.push(o), pkts(h, q.push(o))[i]),
        pkts(h, q.push(o))[i].k == o->Opened_p.kind && pkts(h, q.push(o))[i].pn < y.largest,
    ensures
        !act_ok(h, cfg, l, q.push(o), Act::Pto { k }),
{
    let (p, a) = (o->Opened_p, q.push(o));
    assert(a.drop_last() =~= q);
    assert(has_news(h, cfg, l, a, p.kind));
    let fs = frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n + 1));
    assert(fs.len() == n + 1 && fs.last().f == SpecFrame::Ack(y) && fs.last().k == p.kind);
    assert(waited(h, cfg, l, q, o, n + 1) matches Some(m) && m >= y.largest);
    lemma_waited_stays(h, cfg, l, q, o, n + 1, p.frames.len() as int);
    let w = loss_wait(h, cfg, l, a, p.kind)->0;
    let t = pkts(h, a)[i].time + w.1;
    assert(lost_at(h, cfg, l, a, t));
    crate::critic::timers::lemma_pto_beside_loss_rejects(h, cfg, l, a, k, t);
}

// =====================================================================================================================
// Paths
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
/// MM-144 (fixed), which was too strict: the client's packet comes from the new address `x`, and it gave us no ID to send there with. The
/// connection stays on the path to `to`, whose round trip its timers go by.
pub proof fn lemma_moves_without_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, to: Addr)
    requires
        a.len() > 1 && a.last() is Opened,
        current_path(h, cfg, l, a) == x && current_path(h, cfg, l, a.drop_last()) == to && to != x,
        forall|c: Seq<u8>| !#[trigger] cid_for(h, a, c, x),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
        current_path(h, cfg, l, a.push(Act::Path { to })) == to,
{
    let m = Map::<Seq<u8>, Addr>::empty();
    assert(set_aside(h, a, x, m));
    reveal(path_ok);
    lemma_path_may(h, cfg, l, a, to);
}

proof fn lemma_path_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        path_ok(h, cfg, l, a, to),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
{
    assert(a.len() > 0 && !(a.last() is Gone)) by {
        reveal(path_ok);
    }
}

/// The same of a path that carries no 1200 bytes (RFC 9000 §14.2): act `n` sent it a challenge of that size, and the answer did not come.
pub proof fn lemma_moves_to_small_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, to: Addr, n: int)
    requires
        a.len() > 1 && a.last() is Opened,
        current_path(h, cfg, l, a) == x && current_path(h, cfg, l, a.drop_last()) == to && to != x,
        validated(h, a, x) && small_at(h, cfg, l, a, n, x),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_may(h, cfg, l, a, to);
}

/// The breach: the ID `c` may be used at the client's new address, every other address the client came from has one of its own, and nothing
/// shows that the path is too small. The connection stays behind.
pub proof fn lemma_stays_behind_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, to: Addr)
    requires
        a.len() > 0,
        current_path(h, cfg, l, a) == x,
        cid_for(h, a, c, x),
        forall|y: Addr| #[trigger] addrs(h, a).contains(y) && y != x ==> !without_id(h, a, y),
        !too_small(h, cfg, l, a, x),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    assert(!no_id_for(h, a, x)) by {
        assert forall|m: Map<Seq<u8>, Addr>| !#[trigger] set_aside(h, a, x, m) by {
            if set_aside(h, a, x, m) {
                assert(cid_for(h, a, c, x));
                assert(addrs(h, a).contains(m[c]));
            }
        }
    }
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

proof fn lemma_path_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0,
        !path_ok(h, cfg, l, a, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
}

/// A connection goes to another path when a packet opened, and at no other moment.
pub proof fn lemma_path_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Opened),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

} // verus!
