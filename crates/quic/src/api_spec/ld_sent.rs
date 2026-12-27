//! The packets a connection sends and the history of its loss recovery (`ld_run`) are the same packets: each datagram's
//! packets in flight joined the history in order, with their length on the wire, on the path the datagram went.
use super::ld_run::*;
use crate::api_spec::conn_api::SpecRecord;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::evict::path_slot;
use crate::datagram::{out_packet_len, PathId, SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
use crate::frame::spec_frame_type;
use crate::lifecycle::{IdleTimer, Phase};
use crate::payload::{ack_eliciting, PacketKind};
use vstd::prelude::*;

verus! {

/// The packet carries an ack-eliciting frame (RFC 9002 §2).
pub open spec fn elic(p: SpecOutPacket) -> bool {
    exists|i: int| 0 <= i < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[i]))
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-2
//# Packets are considered in flight when they are ack-eliciting or
//# contain a PADDING frame
pub open spec fn in_flight(p: SpecOutPacket) -> bool {
    ||| elic(p)
    ||| p.padding > 0
    ||| exists|i: int| 0 <= i < p.frames.len() && #[trigger] p.frames[i] is Padding
}

/// The packets of `ps` in flight, in order.
pub open spec fn flying(ps: Seq<SpecOutPacket>) -> Seq<SpecOutPacket>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else if in_flight(ps.last()) {
        flying(ps.drop_last()).push(ps.last())
    } else {
        flying(ps.drop_last())
    }
}

/// The packet carries a PATH_CHALLENGE or a PATH_RESPONSE: its loss is no sign of congestion (RFC 9000 §9.4).
pub open spec fn on_path(p: SpecOutPacket) -> bool {
    exists|i: int| 0 <= i < p.frames.len() && (#[trigger] p.frames[i] is PathChallenge || p.frames[i] is PathResponse)
}

/// A packet that carries one carries nothing else (`build_path_datagram` alone sends them).
pub open spec fn path_alone(p: SpecOutPacket) -> bool {
    on_path(p) ==> forall|i: int| 0 <= i < p.frames.len() ==> #[trigger] p.frames[i] is PathChallenge || p.frames[i] is PathResponse
}

/// A datagram with a packet that carries one has no other packet.
pub open spec fn path_single(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() && on_path(#[trigger] ps[i]) ==> ps.len() == 1
}

/// `x`, a record of its space, is packet `p` sent on `q` at `t`.
pub open spec fn carries(x: (PacketKind, SpecRecord), p: SpecOutPacket, q: PathId, t: u64) -> bool {
    &&& x.0 == p.kind
    &&& x.1.pn == p.pn
    &&& x.1.size == out_packet_len(p)
    &&& x.1.ack_eliciting == elic(p)
    // Every packet in flight that we send is ack-eliciting: PADDING only joins an ack-eliciting Initial.
    &&& elic(p)
    &&& x.1.path == q
    &&& x.1.time == t
    &&& x.1.path_datagram == on_path(p)
    &&& path_alone(p)
    // RFC 9000 §13.3: what must reach the client of its frames.
    &&& x.1.frames == crate::rec_frames::descs(p.frames)
}

/// The records sent went from `a` to `b` by the packets of `ps` in flight, on `q` at `t`, and no other.
#[verifier::opaque]
pub open spec fn sent_more(a: Seq<(PacketKind, SpecRecord)>, b: Seq<(PacketKind, SpecRecord)>, ps: Seq<SpecOutPacket>, q: PathId, t: u64) -> bool {
    &&& b.len() == a.len() + flying(ps).len()
    &&& b.take(a.len() as int) == a
    &&& forall|i: int| 0 <= i < flying(ps).len() ==> carries(b[a.len() + i], #[trigger] flying(ps)[i], q, t)
}

pub proof fn lemma_more_none(a: Seq<(PacketKind, SpecRecord)>, q: PathId, t: u64)
    ensures
        sent_more(a, a, Seq::empty(), q, t),
{
    reveal(sent_more);
    assert(a.take(a.len() as int) =~= a);
}

/// Packet `i` of `s` joins: its record, or nothing when it is not in flight.
pub proof fn lemma_more_step(
    a: Seq<(PacketKind, SpecRecord)>,
    b: Seq<(PacketKind, SpecRecord)>,
    c: Seq<(PacketKind, SpecRecord)>,
    s: Seq<SpecOutPacket>,
    i: int,
    q: PathId,
    t: u64,
)
    requires
        0 <= i < s.len(),
        sent_more(a, b, s.take(i), q, t),
        if in_flight(s[i]) { c.len() == b.len() + 1 && c == b.push(c.last()) && carries(c.last(), s[i], q, t) } else { c == b },
    ensures
        sent_more(a, c, s.take(i + 1), q, t),
{
    reveal(sent_more);
    let (v, u) = (s.take(i), s.take(i + 1));
    assert(u.drop_last() =~= v);
    assert(u.last() == s[i]);
    if in_flight(s[i]) {
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|j: int| 0 <= j < flying(u).len() implies carries(c[a.len() + j], #[trigger] flying(u)[j], q, t) by {
            if j < flying(v).len() {
                assert(flying(u)[j] == flying(v)[j]);
                assert(c[a.len() + j] == b[a.len() + j]);
            }
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# An endpoint also restarts its
//# idle timer when sending an ack-eliciting packet if no other ack-
//# eliciting packets have been sent since last receiving and processing
//# a packet.
/// The idle timer went from `o` to `n` by a send at `t`, of an ack-eliciting packet if `elicits`.
pub open spec fn idle_sent(o: IdleTimer, n: IdleTimer, elicits: bool, t: u64) -> bool {
    n == if elicits && !o.eliciting_since_rx {
        IdleTimer { last: t, eliciting_since_rx: true }
    } else {
        o
    }
}

/// Of the packets sent, one is in flight where one is ack-eliciting.
pub proof fn lemma_flying_elic(a: Seq<(PacketKind, SpecRecord)>, b: Seq<(PacketKind, SpecRecord)>, ps: Seq<SpecOutPacket>, q: PathId, t: u64)
    requires
        sent_more(a, b, ps, q, t),
    ensures
        flying(ps).len() > 0 <==> exists|i: int| 0 <= i < ps.len() && elic(#[trigger] ps[i]),
{
    reveal(sent_more);
    lemma_flying_of(ps);
    if flying(ps).len() > 0 {
        let p = flying(ps)[0];
        assert(carries(b[a.len() + 0int], p, q, t));
        assert(flying(ps).contains(p));
    }
}

proof fn lemma_flying_of(ps: Seq<SpecOutPacket>)
    ensures
        forall|p: SpecOutPacket| #[trigger] flying(ps).contains(p) ==> exists|i: int| 0 <= i < ps.len() && #[trigger] ps[i] == p,
        forall|i: int| 0 <= i < ps.len() && in_flight(#[trigger] ps[i]) ==> flying(ps).len() > 0,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let v = ps.drop_last();
        lemma_flying_of(v);
        assert forall|p: SpecOutPacket| #[trigger] flying(ps).contains(p) implies exists|i: int| 0 <= i < ps.len() && #[trigger] ps[i] == p by {
            let j = choose|j: int| 0 <= j < flying(ps).len() && flying(ps)[j] == p;
            if j < flying(v).len() {
                assert(flying(v)[j] == p);
                assert(flying(v).contains(p));
                let i = choose|i: int| 0 <= i < v.len() && #[trigger] v[i] == p;
                assert(ps[i] == p);
            } else {
                assert(ps[ps.len() - 1] == p);
            }
        }
        assert forall|i: int| 0 <= i < ps.len() && in_flight(#[trigger] ps[i]) implies flying(ps).len() > 0 by {
            if i < v.len() {
                assert(v[i] == ps[i]);
            }
        }
    }
}

/// The datagram of an open connection's poll is what its loss recovery sent, and a poll that gives none sent nothing. A
/// connection that the poll closes gives none either way: a packet built before the close never left. A packet's time is the
/// connection's clock, never before the last one's. The idle timer moves by an ack-eliciting packet alone (`idle_sent`).
pub open spec fn conn_sent_counted(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    let (a, b) = (sents(old.ld.steps), sents(new.ld.steps));
    if old.lc.lc.phase_spec() is Open {
        match r {
            Some(d) => sent_more(a, b, d.packets, path_slot(d.path), clamped(new.now, old.ld.now_state().clock))
                && idle_sent(old.lc.idle, new.lc.idle, flying(d.packets).len() > 0, new.now),
            None => new.lc.lc.phase_spec() is Open ==> b == a && new.lc.idle == old.lc.idle,
        }
    } else {
        b == a && new.lc.idle == old.lc.idle
    }
}

} // verus!
