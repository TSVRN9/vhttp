//! What the statement lets a sent packet hold (docs/areas, mastercheck): each lemma takes something `frame_ok` or
//! `packet_allowed` accepts to something an RFC forbids that it accepts too.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::{frames_fine, lemma_packet_is};
#[cfg(verus_keep_ghost)]
use crate::critic::get::sends::{frame_fine, lemma_few_frames, sent_before};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::{ack_contains, ack_range, SpecAck};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::protect_ok;

verus! {

/// `packet_allowed`, opaque.
#[verifier::opaque]
pub open spec fn packet_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int) -> bool {
    packet_allowed(h, cfg, l, a, now, to, ps, gens, j)
}

/// What a packet needs that has nothing to do with the packets before it.
#[verifier::opaque]
pub open spec fn alone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, p: SpecOutPacket, g: nat) -> bool {
    &&& protect_ok(p)
    &&& keys_of(h, cfg, l, a, p.kind, g) is Some && !discarded(h, cfg, l, a, p.kind)
    &&& gen_ok(h, cfg, l, a, p, g)
    &&& sealed(a, p.kind, g) < conf_limit()
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == p.kind ==> pkts(h, a)[i].pn < p.pn
    &&& cid_for(h, a, p.dcid, to) || theirs(frames_in(h, a), a, p.dcid) && forall|i: int| 0 <= i < p.frames.len() ==> (
    #[trigger] p.frames[i]) is ConnectionClose
    &&& p.kind is OneRtt || tp_ok(h, cfg, l, p.scid)
}

proof fn lemma_alone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
    ensures
        alone(h, cfg, l, a, to, ps[j], gens[j]),
{
    reveal(alone);
}

/// A packet whose frames are allowed.
proof fn lemma_framed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        alone(h, cfg, l, a, to, ps[j], gens[j]),
        forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != ps[j].kind && ps[i].dcid == ps[j].dcid,
        frames_fine(h, cfg, l, a, now, to, ps, j),
    ensures
        packet_fine(h, cfg, l, a, now, to, ps, gens, j),
{
    reveal(alone);
    lemma_packet_is(h, cfg, l, a, now, to, ps, gens, j);
    reveal(packet_fine);
}

proof fn lemma_ping_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr)
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, SpecFrame::Ping),
{
    reveal(frame_fine);
}

/// A PING goes with any packets before it, of other kinds and to the same ID.
proof fn lemma_ping(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        alone(h, cfg, l, a, to, ps[j], gens[j]),
        ps[j].frames.len() == 1 && ps[j].frames[0] is Ping,
        forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != ps[j].kind && ps[i].dcid == ps[j].dcid,
    ensures
        packet_fine(h, cfg, l, a, now, to, ps, gens, j),
{
    lemma_ping_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, 0), ps[j].kind, ps[j].pn, to);
    lemma_few_frames(h, cfg, l, a, now, to, ps, j);
    lemma_framed(h, cfg, l, a, now, to, ps, gens, j);
}

/// What follows a packet does not matter to it.
proof fn lemma_first_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, qs: Seq<
    SpecOutPacket>, ns: Seq<nat>)
    requires
        packet_allowed(h, cfg, l, a, now, to, ps, gens, 0),
        ps[0] == qs[0] && gens[0] == ns[0],
        ps.take(0) == qs.take(0),
    ensures
        packet_fine(h, cfg, l, a, now, to, qs, ns, 0),
{
    reveal(packet_fine);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# A packet with a short header does not include a
//# length, so it can only be the last packet included in a UDP datagram.
/// MM-52: packet `x` may follow the 1-RTT packet `y` in a datagram. The client takes its bytes for the end of `y`, whose tag
/// then fails: it can open neither, and the account has both sent. Shown for a PING; nothing else in `sent_allowed` orders
/// the kinds.
pub proof fn lemma_after_short(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, x: SpecOutPacket, y: SpecOutPacket, g: nat)
    requires
        x.kind is Handshake,
        x.frames.len() == 1 && x.frames[0] is Ping,
        y.kind is OneRtt,
        x.dcid == y.dcid,
        packet_allowed(h, cfg, l, a, now, to, Seq::empty().push(x), Seq::empty().push(0), 0),
        packet_allowed(h, cfg, l, a, now, to, Seq::empty().push(y), Seq::empty().push(g), 0),
    ensures
        packet_fine(h, cfg, l, a, now, to, Seq::empty().push(y).push(x), Seq::empty().push(g).push(0), 0),
        packet_fine(h, cfg, l, a, now, to, Seq::empty().push(y).push(x), Seq::empty().push(g).push(0), 1),
{
    let (ps, gens) = (Seq::empty().push(y).push(x), Seq::<nat>::empty().push(g).push(0));
    assert(ps.take(0) =~= Seq::empty().push(y).take(0));
    lemma_first_of(h, cfg, l, a, now, to, Seq::empty().push(y), Seq::empty().push(g), ps, gens);
    lemma_alone(h, cfg, l, a, now, to, Seq::empty().push(x), Seq::empty().push(0), 0);
    lemma_ping(h, cfg, l, a, now, to, ps, gens, 1);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# After an acknowledgment is received for a packet number space, the
//# sender MUST use a packet number size able to represent more than
//# twice as large a range as the difference between the largest
//# acknowledged packet number and the packet number being sent.
/// MM-53: any size of packet number will do. With 1 byte and 256 packets not acknowledged the client reads another number, and
/// opens nothing.
pub proof fn lemma_short_number(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int,
    q: SpecOutPacket)
    requires
        0 <= j < ps.len(),
        packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
        q == (SpecOutPacket { pn_len: 1, ..ps[j] }),
        protect_ok(q),
    ensures
        packet_allowed(h, cfg, l, a, now, to, ps.update(j, q), gens, j),
{
    assert(ps.update(j, q).take(j) =~= ps.take(j));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.4.1
//# If an
//# endpoint does not implement ECN support or does not have access to
//# received ECN fields, it does not report ECN counts for packets it
//# receives.
/// MM-54: an ACK may report any ECN counts, though the history says nothing of the marks received.
pub proof fn lemma_ecn_invented(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, x: SpecAck,
    ecn: Option<(u64, u64, u64)>)
    requires
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Ack(x)),
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Ack(SpecAck { ecn, ..x })),
{
    let y = SpecAck { ecn, ..x };
    assert forall|n: u64| #[trigger] ack_contains(y, n) implies ack_contains(x, n) by {
        let i = choose|i: int| -1 <= i < y.ranges.len() && (#[trigger] ack_range(y, i)).0 <= n <= ack_range(y, i).1;
        assert(ack_range(x, i) == ack_range(y, i));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
//# Receiving a MAX_STREAM_DATA frame for a locally
//# initiated stream that has not yet been created MUST be treated as a
//# connection error of type STREAM_STATE_ERROR.
/// MM-55: credit may go to a stream the client has not opened, on which it must close the connection.
pub proof fn lemma_credit_unopened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, to: Addr, id: u64, max: u64)
    requires
        frames_in(h, a) == Seq::<Fr>::empty(),
        id % 4 == 0,
        id / 4 < cfg.params@.initial_max_streams_bidi,
    ensures
        frame_ok(h, cfg, l, a, Seq::empty(), k, pn, to, SpecFrame::MaxStreamData { stream_id: id, max }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# The content of a RESET_STREAM frame MUST NOT change when it is
//# sent again.
/// MM-56: a second RESET_STREAM may give another error code than the first.
pub proof fn lemma_reset_changes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64, x: Fr)
    requires
        id % 4 == 0,
        reset_by(frames_in(h, a), id),
        high(s, id) <= u64::MAX,
        x.f == (SpecFrame::ResetStream { stream_id: id, error_code: h3::codes::H3_REQUEST_INCOMPLETE, final_size: high(s, id) as u64 }),
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, x.f),
        frame_ok(
            h,
            cfg,
            l,
            a,
            s.push(x),
            k,
            pn,
            to,
            SpecFrame::ResetStream { stream_id: id, error_code: h3::codes::H3_REQUEST_CANCELLED, final_size: high(s, id) as u64 },
        ),
{
    assert(s.push(x).drop_last() =~= s);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
//# An endpoint
//# that receives a frame with a stream ID exceeding the limit it has
//# sent MUST treat this as a connection error of type
//# STREAM_LIMIT_ERROR; see Section 11 for details on error handling.
/// MM-57: STREAM_DATA_BLOCKED may name our control stream though the client allows no stream of ours, so it must close.
pub proof fn lemma_blocked_past_limit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, to: Addr)
    requires
        l.out.contains_key(3),
        max_streams(frames_in(h, a), false, their_tp(tls(h, cfg, l, a).1).initial_max_streams_uni) == 0,
    ensures
        frame_ok(
            h,
            cfg,
            l,
            a,
            Seq::empty(),
            k,
            pn,
            to,
            SpecFrame::StreamDataBlocked { stream_id: 3, max: may_send(tls(h, cfg, l, a).1, frames_in(h, a), 3) },
        ),
{
}

proof fn lemma_retire_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr)
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, SpecFrame::RetireConnectionId(0)),
{
    reveal(frame_fine);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
//# NOT refer to the Destination Connection ID field of the packet in
//# which the frame is contained.
/// MM-58: a packet to the client's first ID may retire that very ID.
pub proof fn lemma_retires_its_own(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        ps.len() == 1,
        alone(h, cfg, l, a, to, ps[0], gens[0]),
        ps[0].dcid == first_scid(a),
        ps[0].frames.len() == 1 && ps[0].frames[0] == SpecFrame::RetireConnectionId(0),
    ensures
        packet_fine(h, cfg, l, a, now, to, ps, gens, 0),
{
    lemma_retire_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, 0, 0), ps[0].kind, ps[0].pn, to);
    lemma_few_frames(h, cfg, l, a, now, to, ps, 0);
    lemma_framed(h, cfg, l, a, now, to, ps, gens, 0);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# All probe packets sent on a PTO MUST be ack-eliciting.
/// MM-59: what a PTO allows past the window and the burst limit is not used up by a datagram that elicits nothing, padded
/// ACKs say, so any number of them may go past both.
pub proof fn lemma_probes_unspent(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        probes(h, a) > 0,
        x is Sent,
        forall|i: int| 0 <= i < x->Sent_ps.len() ==> !eliciting((#[trigger] x->Sent_ps[i]).frames),
    ensures
        probes(h, a.push(x)) == probes(h, a),
        burst(h, a.push(x)) == burst(h, a),
{
    assert(a.push(x).drop_last() =~= a);
}

/// The findings of this file, for `account::lemma_account_findings`: packets `p` and `q`, frame `x`.
pub proof fn lemma_outgoing_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, p: SpecOutPacket, q: SpecOutPacket, g: nat, id: u64)
{
    let (e, n) = (Seq::<SpecOutPacket>::empty(), Seq::<nat>::empty());
    if p.kind is Handshake && p.frames.len() == 1 && p.frames[0] is Ping && q.kind is OneRtt && p.dcid == q.dcid && packet_allowed(
        h,
        cfg,
        l,
        a,
        now,
        to,
        e.push(p),
        n.push(0),
        0,
    ) && packet_allowed(h, cfg, l, a, now, to, e.push(q), n.push(g), 0) {
        lemma_after_short(h, cfg, l, a, now, to, p, q, g);
    }
    let q1 = SpecOutPacket { pn_len: 1, ..q };
    if packet_allowed(h, cfg, l, a, now, to, e.push(q), n.push(g), 0) && protect_ok(q1) {
        lemma_short_number(h, cfg, l, a, now, to, e.push(q), n.push(g), 0, q1);
    }
    let s = frames_out(h, a);
    if q.frames.len() > 0 && q.frames[0] is Ack && frame_ok(h, cfg, l, a, s, q.kind, q.pn, to, q.frames[0]) {
        lemma_ecn_invented(h, cfg, l, a, s, q.kind, q.pn, to, q.frames[0]->Ack_0, Some((1, 2, 3)));
    }
    if frames_in(h, a) == Seq::<Fr>::empty() && id % 4 == 0 && id / 4 < cfg.params@.initial_max_streams_bidi {
        lemma_credit_unopened(h, cfg, l, a, q.kind, q.pn, to, id, 1);
    }
    if id % 4 == 0 && reset_by(frames_in(h, a), id) && high(s, id) <= u64::MAX {
        let f = SpecFrame::ResetStream { stream_id: id, error_code: h3::codes::H3_REQUEST_INCOMPLETE, final_size: high(s, id) as u64 };
        lemma_reset_changes(h, cfg, l, a, s, q.kind, q.pn, to, id, Fr { k: q.kind, pn: q.pn, now, peer: to, f });
    }
    if l.out.contains_key(3) && max_streams(frames_in(h, a), false, their_tp(tls(h, cfg, l, a).1).initial_max_streams_uni) == 0 {
        lemma_blocked_past_limit(h, cfg, l, a, q.kind, q.pn, to);
    }
    if alone(h, cfg, l, a, to, q, g) && q.dcid == first_scid(a) && q.frames.len() == 1 && q.frames[0] == SpecFrame::RetireConnectionId(0) {
        lemma_retires_its_own(h, cfg, l, a, now, to, e.push(q), n.push(g));
    }
    let x = Act::Sent { at: now as int, ps: e.push(q), gens: n.push(g) };
    if probes(h, a) > 0 && !eliciting(q.frames) {
        lemma_probes_unspent(h, a, x);
    }
}

} // verus!
