//! The packets a connection sends and the history of its loss recovery (`ld_run`) are the same packets: each datagram's
//! packets in flight joined the history in order, with their length on the wire, on the path the datagram went.
use super::ld_run::*;
use crate::api_spec::conn_api::SpecRecord;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::evict::path_slot;
use crate::datagram::{out_packet_len, PathId, SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
use crate::frame::spec_frame_type;
use crate::lifecycle::Phase;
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

/// `x`, a record of its space, is packet `p` sent on `q`.
pub open spec fn carries(x: (PacketKind, SpecRecord), p: SpecOutPacket, q: PathId) -> bool {
    &&& x.0 == p.kind
    &&& x.1.pn == p.pn
    &&& x.1.size == out_packet_len(p)
    &&& x.1.ack_eliciting == elic(p)
    &&& x.1.path == q
}

/// The records sent went from `a` to `b` by the packets of `ps` in flight, on `q`, and no other.
#[verifier::opaque]
pub open spec fn sent_more(a: Seq<(PacketKind, SpecRecord)>, b: Seq<(PacketKind, SpecRecord)>, ps: Seq<SpecOutPacket>, q: PathId) -> bool {
    &&& b.len() == a.len() + flying(ps).len()
    &&& b.take(a.len() as int) == a
    &&& forall|i: int| 0 <= i < flying(ps).len() ==> carries(b[a.len() + i], #[trigger] flying(ps)[i], q)
}

pub proof fn lemma_more_none(a: Seq<(PacketKind, SpecRecord)>, q: PathId)
    ensures
        sent_more(a, a, Seq::empty(), q),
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
)
    requires
        0 <= i < s.len(),
        sent_more(a, b, s.take(i), q),
        if in_flight(s[i]) { c.len() == b.len() + 1 && c == b.push(c.last()) && carries(c.last(), s[i], q) } else { c == b },
    ensures
        sent_more(a, c, s.take(i + 1), q),
{
    reveal(sent_more);
    let (t, u) = (s.take(i), s.take(i + 1));
    assert(u.drop_last() =~= t);
    assert(u.last() == s[i]);
    if in_flight(s[i]) {
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|j: int| 0 <= j < flying(u).len() implies carries(c[a.len() + j], #[trigger] flying(u)[j], q) by {
            if j < flying(t).len() {
                assert(flying(u)[j] == flying(t)[j]);
                assert(c[a.len() + j] == b[a.len() + j]);
            }
        }
    }
}

/// The datagram of an open connection's poll is what its loss recovery sent, and a poll that gives none sent nothing. A
/// connection that the poll closes gives none either way: a packet built before the close never left.
pub open spec fn conn_sent_counted(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    let (a, b) = (sents(old.ld.steps), sents(new.ld.steps));
    if old.lc.lc.phase_spec() is Open {
        match r {
            Some(d) => sent_more(a, b, d.packets, path_slot(d.path)),
            None => new.lc.lc.phase_spec() is Open ==> b == a,
        }
    } else {
        b == a
    }
}

} // verus!
