//! What the statement lets a sent packet hold (docs/areas, mastercheck): MM-52 to MM-59, fixed by a2735a52. Each lemma was
//! something an RFC forbids that `frame_ok`, `packet_allowed` or `sent_allowed` accepted.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::timers::some_count;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::BURST;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, pow2};

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# A packet with a short header does not include a
//# length, so it can only be the last packet included in a UDP datagram.
/// MM-52 (fixed): a packet follows the 1-RTT packet `i` in a datagram.
pub proof fn lemma_after_short_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int,
    j: int)
    requires
        0 <= i < j < ps.len(),
        ps[i].kind is OneRtt,
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# After an acknowledgment is received for a packet number space, the
//# sender MUST use a packet number size able to represent more than
//# twice as large a range as the difference between the largest
//# acknowledged packet number and the packet number being sent.
/// MM-53 (fixed): a packet number of 1 byte with 128 or more packets not acknowledged.
pub proof fn lemma_short_number_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, m: u64)
    requires
        ps[j].pn_len == 1,
        top_named(frames_in(h, a), ps[j].kind) == Some(m),
        ps[j].pn >= m + 128,
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
    lemma2_to64();
    assert(pow2(8) == 256);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.4.1
//# If an
//# endpoint does not implement ECN support or does not have access to
//# received ECN fields, it does not report ECN counts for packets it
//# receives.
/// MM-54 (fixed): an ACK reports ECN counts, though the history says nothing of the marks received.
pub proof fn lemma_ecn_invented_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, x: quic::ack::SpecAck)
    requires
        x.ecn is Some,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Ack(x)),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.10
//# Receiving a MAX_STREAM_DATA frame for a locally
//# initiated stream that has not yet been created MUST be treated as a
//# connection error of type STREAM_STATE_ERROR.
/// MM-55 (fixed): credit goes to a stream the client has not opened.
pub proof fn lemma_credit_unopened_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64, max: u64)
    requires
        frames_in(h, a) == Seq::<Fr>::empty(),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::MaxStreamData { stream_id: id, max }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# The content of a RESET_STREAM frame MUST NOT change when it is
//# sent again.
/// MM-56 (fixed): a second RESET_STREAM gives another error code than the first.
pub proof fn lemma_reset_changes_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, id: u64, i: int, c: u64,
    e: u64, n: u64, m: u64)
    requires
        0 <= i < s.len(),
        s[i].f == (SpecFrame::ResetStream { stream_id: id, error_code: c, final_size: n }),
        e != c,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: e, final_size: m }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
//# An endpoint
//# that receives a frame with a stream ID exceeding the limit it has
//# sent MUST treat this as a connection error of type
//# STREAM_LIMIT_ERROR; see Section 11 for details on error handling.
/// MM-57 (fixed): STREAM_DATA_BLOCKED names our control stream though the client allows no stream of ours.
pub proof fn lemma_blocked_past_limit_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, max: u64)
    requires
        max_streams(frames_in(h, a), false, their_tp(tls(h, cfg, l, a).1).initial_max_streams_uni) == 0,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::StreamDataBlocked { stream_id: 3, max }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
//# NOT refer to the Destination Connection ID field of the packet in
//# which the frame is contained.
/// MM-58 (fixed): a packet to the client's first ID, given under one number, retires that very ID.
pub proof fn lemma_retires_its_own_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        ps[j].dcid == first_scid(a),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] == SpecFrame::RetireConnectionId(0),
        // RFC 9000 §19.15 lets a server not notice one ID under two
        !twice_given(h, a, ps[j].dcid),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
    assert(is_seq(frames_in(h, a), a, 0, ps[j].dcid));
    assert forall|s: u64| !#[trigger] held_id(h, a, ps[j], s) by {
        if held_id(h, a, ps[j], s) {
            assert(s != 0);
            assert(is_seq(frames_in(h, a), a, s, ps[j].dcid));
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# All probe packets sent on a PTO MUST be ack-eliciting.
/// MM-59 (fixed): a datagram that elicits nothing goes past the window, or the burst limit, on what a PTO allows.
pub proof fn lemma_probes_unspent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        some_count(h, at, ps),
        forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames),
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ps_flight(ps) > cc(h, a, ev_peer(h[at])).cwnd || burst(h, cfg, l, a, false) + ps_flight(ps) > BURST,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

} // verus!
