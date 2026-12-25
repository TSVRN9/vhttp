//! What the frame helpers and the commit say of a transmit (spec fns and lemmas).

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{frame_push, scratch};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use crate::sent::RecFrame;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p6::has_response;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// What `poll_transmit` guarantees of a datagram it returns, `o` the connection before it and `c`
/// after.
pub open spec fn transmit_ok(o: Connection, c: Connection, d: SpecOutDatagram) -> bool {
    // P16.
    &&& out_datagram_len(d) <= MAX_DATAGRAM
    // One packet a level at most, and one at least: an empty datagram says nothing to anyone.
    &&& 1 <= d.packets.len() <= 3
    // RFC 9000 §12.2: nothing can follow a short header.
    &&& one_rtt_last(d.packets)
    &&& one_a_level(d.packets)
    // P7.
    &&& forall|i: int|
        0 <= i < d.packets.len() ==> out_packet_wf(
            #[trigger] d.packets[i],
            c.sent(d.packets[i].kind).largest_acked_spec(),
        )
    // P4: fresh packet numbers, strictly increasing per space.
    &&& forall|i: int|
        0 <= i < d.packets.len() ==> o.sent((#[trigger] d.packets[i]).kind).next_pn_spec()
            <= d.packets[i].pn
    &&& forall|k: PacketKind| #[trigger] pns_ok(packets_pns(d.packets, k), c.sent(k).next_pn_spec())
    // §13.1: a space's next number moves only by the packets sent, so an ACK for one below it is of a packet we sent.
    &&& forall|k: PacketKind| pns_built(#[trigger] packets_pns(d.packets, k), o.sent(k).next_pn_spec(), c.sent(k).next_pn_spec())
    // P5.
    &&& forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> (
        #[trigger] d.packets[i].frames[j] matches SpecFrame::Ack(a) ==> forall|pn: u64|
            #[trigger] ack_contains(a, pn) ==> c.recv(d.packets[i].kind).seen().contains(pn))
    // §13.2.5: with the time since the largest came; §19.16: only connection IDs the client gave or told of are retired.
    &&& forall|i: int| 0 <= i < d.packets.len() ==> c.packet_said(o, #[trigger] d.packets[i])
    // P9.
    &&& forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j]
            is HandshakeDone ==> c.live(PacketKind::OneRtt)
    // Master clause A: every STREAM frame carries what the application wrote there (RFC 9000 §2.2).
    &&& forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> frame_written(o.streams_view(), #[trigger] d.packets[i].frames[j])
    // Master clause B: our connection IDs and their reset tokens are the ones drawn (conn/cid_log.rs).
    &&& forall|i: int| 0 <= i < d.packets.len() ==> packet_drawn(o.draws_spec(), #[trigger] d.packets[i])
    // RFC 9001 §4.1.3, §4.9.1: a packet goes under a level whose send keys exist (a discarded one sends nothing, nor one TLS
    // has not given yet). The 1-RTT
    // level may open in this very step (half_rtt.rs), so it is `c`'s that counts.
    &&& forall|i: int|
        0 <= i < d.packets.len() ==> o.tx_keyed((#[trigger] d.packets[i]).kind) || (d.packets[i].kind is OneRtt && c.tx_open())
    // RFC 9001 §4, §4.9: CRYPTO data at the level TLS wrote it.
    &&& dgram_crypto(d, c.tls_out())
    // RFC 9000 §13.2.1: no owed ACK is forgotten, and a lone ACK answers an ack-eliciting packet.
    &&& forall|k: PacketKind| #[trigger] acks_told(o.recv(k), c.recv(k), k, d.packets)
    // RFC 9000 §10.2.1: a CONNECTION_CLOSE leaves only a connection that is closing, so what follows one is the close again (P3).
    &&& o.phase_spec() is Open ==> no_close(d)
}

/// `transmit_ok`'s last conjunct, from the state after a step that wrote nothing.
pub(super) proof fn lemma_datagram_written(o: Option<Streams>, m: Option<Streams>, d: SpecOutDatagram)
    requires
        writes_kept(o, m),
        forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> frame_written(m, #[trigger] d.packets[i].frames[j]),
    ensures
        forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> frame_written(o, #[trigger] d.packets[i].frames[j]),
{
    assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies frame_written(
        o,
        #[trigger] d.packets[i].frames[j],
    ) by {
        lemma_written_kept(o, m, d.packets[i].frames);
    }
}

/// A packet of `s` is in its space's packet number list.
pub(super) proof fn lemma_pns_member(s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        packets_pns(s, s[i].kind).contains(s[i].pn),
    decreases s.len(),
{
    let k = s[i].kind;
    let q = s.drop_last();
    if i == s.len() - 1 {
        assert(packets_pns(s, k) == packets_pns(q, k).push(s[i].pn));
        assert(packets_pns(s, k).last() == s[i].pn);
    } else {
        lemma_pns_member(q, i);
        assert(q[i] == s[i]);
        let a = packets_pns(q, k);
        let j = choose|j: int| 0 <= j < a.len() && a[j] == s[i].pn;
        if s.last().kind == k {
            assert(packets_pns(s, k) == a.push(s.last().pn));
            assert(packets_pns(s, k)[j] == s[i].pn);
        }
    }
}

/// Every packet of a datagram `transmit_ok` accepts has a packet number below its space's `pn_end`: P4
/// puts it below its space's `next_pn`, which `wf_pn` bounds by it.
pub(super) proof fn lemma_transmit_pn_max(o: Connection, c: Connection, d: SpecOutDatagram)
    requires
        c.wf(),
        transmit_ok(o, c, d),
    ensures
        forall|i: int| 0 <= i < d.packets.len() ==> (#[trigger] d.packets[i]).pn < pn_end(d.packets[i].kind),
{
    reveal(parts::wf_parts);
    assert forall|i: int| 0 <= i < d.packets.len() implies (#[trigger] d.packets[i]).pn < pn_end(d.packets[i].kind) by {
        let k = d.packets[i].kind;
        lemma_pns_member(d.packets, i);
        reveal(parts::wf_pn);
        reveal(Connection::sent);
        assert(c.wf_pn());
        c.rs.lemma_wf();
        c.rs.store(k).lemma_wf();
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        let s = packets_pns(d.packets, k);
        assert(pns_ok(s, c.sent(k).next_pn_spec()));
        let j = choose|j: int| 0 <= j < s.len() && s[j] == d.packets[i].pn;
        assert(s[j] < c.sent(k).next_pn_spec());
    }
}

/// A datagram with an ack-eliciting Initial in it.
pub open spec fn has_eliciting_initial(s: Seq<SpecOutPacket>) -> bool {
    exists|i: int, j: int|
        0 <= i < s.len() && s[i].kind is Initial && 0 <= j < s[i].frames.len() && ack_eliciting(
            spec_frame_type(#[trigger] s[i].frames[j]),
        )
}

/// Ruling P6F3-R1: an ack-eliciting Initial is packet 0, with a 2-byte Length, so `pad_first` can pad
/// it to 1200 by exactly the gap. Opaque: the build chain only forwards it.
#[verifier::opaque]
pub(super) open spec fn init_first(s: Seq<SpecOutPacket>) -> bool {
    has_eliciting_initial(s) ==> s.len() >= 1 && s[0].kind is Initial && length_field(s[0]) >= 64
}

/// `init_first` survives a pushed packet of space `k`: an Initial only into an empty datagram.
pub(super) proof fn lemma_init_first_push(s: Seq<SpecOutPacket>, v: SpecOutPacket, k: PacketKind, eliciting: bool)
    requires
        init_first(s),
        v.kind == k,
        k is Initial ==> s.len() == 0,
        eliciting == exists|i: int| 0 <= i < v.frames.len() && ack_eliciting(spec_frame_type(#[trigger] v.frames[i])),
        k is Initial && eliciting ==> length_field(v) >= 64,
    ensures
        init_first(s.push(v)),
{
    reveal(init_first);
    let s2 = s.push(v);
    assert(s2[s.len() as int] == v);
    if has_eliciting_initial(s2) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < s2.len() && s2[i].kind is Initial && 0 <= j < s2[i].frames.len() && ack_eliciting(
                spec_frame_type(#[trigger] s2[i].frames[j]),
            );
        if i < s.len() {
            assert(s2[i] == s[i]);
            assert(has_eliciting_initial(s));
            assert(s2[0] == s[0]);
        } else {
            assert(v.frames[j] == s2[i].frames[j]);
            assert(eliciting);
            if s.len() > 0 {
                assert(s2[0] == s[0]);
            }
        }
    }
}

pub(super) proof fn lemma_init_first_empty()
    ensures
        init_first(Seq::<SpecOutPacket>::empty()),
{
    reveal(init_first);
}

/// P2 (§14.1): an ack-eliciting Initial goes out in exactly 1200 bytes.
pub open spec fn initial_padded(d: SpecOutDatagram) -> bool {
    has_eliciting_initial(d.packets) ==> out_datagram_len(d) == 1200
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Senders MUST NOT coalesce QUIC packets
//# with different connection IDs into a single UDP datagram.
/// P6: one Destination Connection ID in a datagram.
pub open spec fn same_dcid(d: SpecOutDatagram) -> bool {
    forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets.len() ==> #[trigger] d.packets[i].dcid
            == #[trigger] d.packets[j].dcid
}

/// P3: only CONNECTION_CLOSE, and no padding, so nothing of it is in flight (RFC 9002 §2).
pub open spec fn only_close(d: SpecOutDatagram) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> #[trigger] d.packets[i].frames[j]
            is ConnectionClose
    &&& forall|i: int| 0 <= i < d.packets.len() ==> (#[trigger] d.packets[i]).padding == 0
}

/// P17 (§14.2): what a path that cannot carry 1200 bytes may be sent: probes, in a 1200-byte
/// datagram if one answers the peer, and CONNECTION_CLOSE.
pub open spec fn mtu_failed_frames(d: SpecOutDatagram) -> bool {
    forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> {
            &&& #[trigger] d.packets[i].frames[j] is PathChallenge || d.packets[i].frames[j] is PathResponse
                || d.packets[i].frames[j] is Padding || d.packets[i].frames[j] is ConnectionClose
            &&& d.packets[i].frames[j] is PathResponse ==> out_datagram_len(d) == 1200
        }
}

/// `d`'s frames are all PATH_CHALLENGE or PATH_RESPONSE; its padding is not a frame here.
pub open spec fn only_path_frames(d: SpecOutDatagram) -> bool {
    forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> #[trigger] d.packets[i].frames[j]
            is PathResponse || d.packets[i].frames[j] is PathChallenge
}

/// P12's datagram half (§8.2.2), `a` and `b` its path before and after: if `d` carries a PATH_RESPONSE, its one packet
/// starts with every response `a` owed, oldest first, each once, holds no other, and all of them are taken (ruling
/// CONN-IF2-R4: a path's owed responses share a datagram).
pub open spec fn responses_from(a: SpecPath, b: SpecPath, d: SpecOutDatagram) -> bool {
    has_response(d) ==> {
        &&& d.packets.len() == 1
        &&& a.responses.len() <= d.packets[0].frames.len()
        &&& forall|j: int|
            0 <= j < d.packets[0].frames.len() ==> if j < a.responses.len() {
                #[trigger] d.packets[0].frames[j] == SpecFrame::PathResponse(a.responses[j]@)
            } else {
                !(d.packets[0].frames[j] is PathResponse)
            }
        &&& b.responses.len() == 0
        &&& b.responses_taken == a.responses_taken + a.responses
    }
}

/// A PATH_CHALLENGE or PATH_RESPONSE in `d`.
pub open spec fn carries_path_frame(d: SpecOutDatagram) -> bool {
    exists|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && (#[trigger] d.packets[i].frames[j]
            is PathChallenge || d.packets[i].frames[j] is PathResponse)
}

/// P13 (§8.2.1, §8.2.2): such a datagram is 1200 bytes, unless the path's budget, `budget` before
/// this send, was under that.
pub open spec fn path_expanded(d: SpecOutDatagram, budget: u64) -> bool {
    carries_path_frame(d) ==> out_datagram_len(d) == 1200 || budget < 1200
}

/// No STREAM-layer frame: `Streams::poll_frames` is their only sender.
pub open spec fn plain_frames(sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> !is_stream_layer_frame(#[trigger] sf[i])
}

/// `polled` without the HANDSHAKE_DONE it may start with: the frames `Streams::poll_frames` returned.
pub open spec fn polled_streams(polled: Seq<SpecFrame>) -> Seq<SpecFrame> {
    if polled.len() > 0 && polled[0] is HandshakeDone {
        polled.skip(1)
    } else {
        polled
    }
}

/// P8: the STREAM-layer frames of `d` are exactly `polled`'s, in order, at the end of its last packet, which carries
/// `polled`'s HANDSHAKE_DONE if it has one.
pub open spec fn polled_placed(polled: Seq<SpecFrame>, d: SpecOutDatagram) -> bool {
    let n = d.packets.len() as int;
    &&& forall|m: int| 0 <= m < n - 1 ==> plain_frames((#[trigger] d.packets[m]).frames)
    &&& if n == 0 { polled.len() == 0 } else { in_tail(polled, d.packets[n - 1].frames, 0) }
}

/// `f` is a frame of `d`.
pub open spec fn frame_in_datagram(d: SpecOutDatagram, f: SpecFrame) -> bool {
    exists|m: int, n: int|
        0 <= m < d.packets.len() && 0 <= n < d.packets[m].frames.len() && #[trigger] d.packets[m].frames[n] == f
}

/// The (sequence number, CID) of each NEW_CONNECTION_ID frame in `sf`, in order.
pub open spec fn ids_of(sf: Seq<SpecFrame>) -> Seq<(u64, Seq<u8>)>
    decreases sf.len(),
{
    if sf.len() == 0 {
        Seq::empty()
    } else {
        let a = ids_of(sf.drop_last());
        match sf.last() {
            SpecFrame::NewConnectionId { seq, cid, .. } => a.push((seq, cid)),
            _ => a,
        }
    }
}

pub open spec fn no_new_id(sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> !(#[trigger] sf[i] is NewConnectionId)
}

pub proof fn lemma_ids_none(sf: Seq<SpecFrame>)
    requires
        no_new_id(sf),
    ensures
        ids_of(sf).len() == 0,
    decreases sf.len(),
{
    if sf.len() > 0 {
        assert(!(sf[sf.len() - 1] is NewConnectionId));
        lemma_ids_none(sf.drop_last());
    }
}

pub proof fn lemma_ids_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        ids_of(a + b) == ids_of(a) + ids_of(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(ids_of(a) + ids_of(b) =~= ids_of(a));
    } else {
        lemma_ids_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(ids_of(a + b) =~= ids_of(a) + ids_of(b));
    }
}

/// The frames went from `f0` to `f1` and the NEW_CONNECTION_IDs sent from `s0` to `s1`: by the same ones.
#[verifier::opaque]
pub open spec fn ids_out(s0: Seq<(u64, Seq<u8>)>, f0: Seq<SpecFrame>, s1: Seq<(u64, Seq<u8>)>, f1: Seq<SpecFrame>) -> bool {
    exists|t: Seq<(u64, Seq<u8>)>| #[trigger] (s0 + t) == s1 && ids_of(f1) == ids_of(f0) + t
}

/// No NEW_CONNECTION_ID, and none sent.
pub(super) proof fn lemma_ids_out_same(s: Seq<(u64, Seq<u8>)>, f: Seq<SpecFrame>)
    ensures
        ids_out(s, f, s, f),
{
    reveal(ids_out);
    let t = Seq::<(u64, Seq<u8>)>::empty();
    assert(s + t =~= s);
    assert(ids_of(f) + t =~= ids_of(f));
}

pub(super) proof fn lemma_ids_out_trans(s0: Seq<(u64, Seq<u8>)>, f0: Seq<SpecFrame>, s1: Seq<(u64, Seq<u8>)>, f1: Seq<SpecFrame>, s2: Seq<(u64, Seq<u8>)>, f2: Seq<SpecFrame>)
    requires
        ids_out(s0, f0, s1, f1),
        ids_out(s1, f1, s2, f2),
    ensures
        ids_out(s0, f0, s2, f2),
{
    reveal(ids_out);
    let t = choose|t: Seq<(u64, Seq<u8>)>| #[trigger] (s0 + t) == s1 && ids_of(f1) == ids_of(f0) + t;
    let u = choose|u: Seq<(u64, Seq<u8>)>| #[trigger] (s1 + u) == s2 && ids_of(f2) == ids_of(f1) + u;
    assert(s0 + (t + u) =~= s2);
    assert(ids_of(f2) =~= ids_of(f0) + (t + u));
}

pub(super) proof fn lemma_ids_out_refl(s: Seq<(u64, Seq<u8>)>, f: Seq<SpecFrame>)
    ensures
        ids_out(s, f, s, f),
{
    reveal(ids_out);
    let t = Seq::<(u64, Seq<u8>)>::empty();
    assert(s + t =~= s);
    assert(ids_of(f) + t =~= ids_of(f));
}

/// The frames polled issue no connection ID, so the frames so far issue the same ones.
pub(super) proof fn lemma_polled_ids(v0: Seq<SpecFrame>, v1: Seq<SpecFrame>)
    requires
        extends(v0, v1),
        no_new_id(v1.skip(v0.len() as int)),
    ensures
        ids_of(v1) == ids_of(v0),
{
    let b = v1.skip(v0.len() as int);
    lemma_ids_none(b);
    lemma_ids_cat(v0, b);
    assert(v0 + b =~= v1);
    assert(ids_of(v0) + ids_of(b) =~= ids_of(v0));
}

/// No frame a stream poll returns is a NEW_CONNECTION_ID.
pub(super) proof fn lemma_polled_no_id(s0: Streams, out0: Seq<Frame>, out1: Seq<Frame>)
    requires
        out0.len() <= out1.len(),
        ({
            let new = out1.skip(out0.len() as int);
            forall|k: int| 0 <= k < new.len() ==> polled_rule(s0, (#[trigger] new[k])@)
        }),
    ensures
        no_new_id(frames_view(out1).skip(out0.len() as int)),
{
    let new = out1.skip(out0.len() as int);
    let v = frames_view(out1).skip(out0.len() as int);
    assert forall|i: int| 0 <= i < v.len() implies !(#[trigger] v[i] is NewConnectionId) by {
        assert(v[i] == new[i]@);
        assert(polled_rule(s0, new[i]@));
    }
}

/// One more frame, no RETIRE_CONNECTION_ID or one `q` may send.
pub(super) proof fn lemma_retire_push(v: Seq<SpecFrame>, f: SpecFrame, q: PeerCids)
    requires
        f matches SpecFrame::RetireConnectionId(s) ==> q.may_retire(s),
    ensures
        frames_retire(v, q) ==> frames_retire(v.push(f), q),
{
    reveal(frames_retire);
}

pub(super) proof fn lemma_retire_same(v: Seq<SpecFrame>, a: PeerCids, b: PeerCids)
    requires
        told_same(a, b),
    ensures
        frames_retire(v, a) == frames_retire(v, b),
{
    reveal(frames_retire);
}

/// No frame a stream poll returns is a RETIRE_CONNECTION_ID.
pub(super) proof fn lemma_polled_retire(s0: Streams, out0: Seq<Frame>, out1: Seq<Frame>, q: PeerCids)
    requires
        out0.len() <= out1.len(),
        out1.subrange(0, out0.len() as int) == out0,
        ({
            let new = out1.skip(out0.len() as int);
            forall|k: int| 0 <= k < new.len() ==> polled_rule(s0, (#[trigger] new[k])@)
        }),
    ensures
        frames_retire(frames_view(out0), q) ==> frames_retire(frames_view(out1), q),
{
    reveal(frames_retire);
    let n = out0.len() as int;
    let (v0, v1) = (frames_view(out0), frames_view(out1));
    if frames_retire(v0, q) {
        assert forall|j: int| 0 <= j < v1.len() implies ((#[trigger] v1[j]) matches SpecFrame::RetireConnectionId(s) ==> q.may_retire(s)) by {
            if j < n {
                assert(out1.subrange(0, n)[j] == out1[j]);
                assert(v0[j] == v1[j]);
            } else {
                assert(polled_rule(s0, out1.skip(n)[j - n]@));
            }
        }
    }
}

/// A packet's leading ACK and PING retire nothing.
pub(super) proof fn lemma_lead_retire(sf0: Seq<SpecFrame>, sf: Seq<SpecFrame>, q: PeerCids)
    requires
        sf0.len() <= 1,
        sf0.len() == 1 ==> sf0[0] is Ack,
        extends(sf0, sf),
        sf.len() <= sf0.len() + 1,
        sf.len() == sf0.len() + 1 ==> sf.last() is Ping,
    ensures
        frames_retire(sf, q),
{
    reveal(frames_retire);
}

/// Frames added that are no NEW_CONNECTION_ID, and none sent.
pub(super) proof fn lemma_ids_out_none(s: Seq<(u64, Seq<u8>)>, f0: Seq<SpecFrame>, f1: Seq<SpecFrame>)
    requires
        extends(f0, f1),
        no_new_id(f1.skip(f0.len() as int)),
    ensures
        ids_out(s, f0, s, f1),
{
    reveal(ids_out);
    let b = f1.skip(f0.len() as int);
    let t = Seq::<(u64, Seq<u8>)>::empty();
    assert(f1 =~= f0 + b);
    lemma_ids_cat(f0, b);
    lemma_ids_none(b);
    assert(s + t =~= s);
    assert(ids_of(f0) + ids_of(b) =~= ids_of(f0) + t);
}

/// A NEW_CONNECTION_ID placed and counted as sent.
pub(super) proof fn lemma_ids_out_push(s: Seq<(u64, Seq<u8>)>, f0: Seq<SpecFrame>, f: SpecFrame)
    requires
        f is NewConnectionId,
    ensures
        ids_out(s, f0, s.push((f->NewConnectionId_seq, f->NewConnectionId_cid)), f0.push(f)),
{
    reveal(ids_out);
    let x = (f->NewConnectionId_seq, f->NewConnectionId_cid);
    assert(f0.push(f).drop_last() =~= f0);
    assert(s + seq![x] =~= s.push(x));
    assert(ids_of(f0.push(f)) =~= ids_of(f0) + seq![x]);
}

/// The frames a packet starts with are no NEW_CONNECTION_ID.
pub(super) proof fn lemma_ids_out_from(s0: Seq<(u64, Seq<u8>)>, f0: Seq<SpecFrame>, s1: Seq<(u64, Seq<u8>)>, f1: Seq<SpecFrame>)
    requires
        ids_out(s0, f0, s1, f1),
        no_new_id(f0),
    ensures
        s1 == s0 + ids_of(f1),
{
    reveal(ids_out);
    lemma_ids_none(f0);
    let t = choose|t: Seq<(u64, Seq<u8>)>| #[trigger] (s0 + t) == s1 && ids_of(f1) == ids_of(f0) + t;
    assert(ids_of(f1) =~= t);
}

/// The frames of the packets `ps`, in order.
pub open spec fn sent_frames(ps: Seq<SpecOutPacket>) -> Seq<SpecFrame>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        sent_frames(ps.drop_last()) + ps.last().frames
    }
}

/// Packet `v` joins the packets `s`.
pub(super) proof fn lemma_ids_out_packet(s0: Seq<(u64, Seq<u8>)>, s: Seq<SpecOutPacket>, v: SpecOutPacket)
    ensures
        ids_out(s0, sent_frames(s), s0 + ids_of(v.frames), sent_frames(s.push(v))),
{
    reveal(ids_out);
    assert(s.push(v).drop_last() =~= s);
    lemma_ids_cat(sent_frames(s), v.frames);
}

/// None owed left, and the frames only grew.
pub(super) proof fn lemma_rets_more(p0: Seq<u64>, f0: Seq<SpecFrame>, p1: Seq<u64>, f1: Seq<SpecFrame>)
    requires
        forall|s: u64| #[trigger] p0.contains(s) ==> p1.contains(s),
        extends(f0, f1),
    ensures
        rets_out(p0, f0, p1, f1),
{
    reveal(rets_out);
    assert forall|s: u64| #[trigger] retire_due(p0, f0, s) implies retire_due(p1, f1, s) by {
        if f0.contains(SpecFrame::RetireConnectionId(s)) {
            let i = choose|i: int| 0 <= i < f0.len() && f0[i] == SpecFrame::RetireConnectionId(s);
            assert(f1[i] == f0[i]);
        }
    }
}

/// A call that touches none of those owed, and sends nothing.
pub(super) proof fn lemma_rets_none(p: Seq<u64>)
    ensures
        rets_out(p, Seq::empty(), p, Seq::empty()),
{
    reveal(rets_out);
}

/// A poll's: the teardown before it (`o` to `m`) keeps those owed, and the mark after it (`n` to `c`).
pub(super) proof fn lemma_rets_polled(o: PeerCids, m: PeerCids, n: PeerCids, c: PeerCids, r: Option<SpecOutDatagram>)
    requires
        rets_kept(o, m),
        rets_sent(m, n, r),
        rets_kept(n, c),
    ensures
        rets_sent(o, c, r),
{
    let f = match r {
        Some(d) => sent_frames(d.packets),
        None => Seq::empty(),
    };
    lemma_rets_more(o.retire_pending_spec(), Seq::empty(), m.retire_pending_spec(), Seq::empty());
    lemma_rets_more(n.retire_pending_spec(), f, c.retire_pending_spec(), f);
    lemma_rets_trans(o.retire_pending_spec(), Seq::empty(), m.retire_pending_spec(), Seq::empty(), n.retire_pending_spec(), f);
    lemma_rets_trans(o.retire_pending_spec(), Seq::empty(), n.retire_pending_spec(), f, c.retire_pending_spec(), f);
}

/// The first one owed goes in frame `g`.
pub(super) proof fn lemma_rets_push(p0: Seq<u64>, f0: Seq<SpecFrame>, p1: Seq<u64>, g: SpecFrame)
    requires
        p1 == p0 || p0.len() > 0 && p1 == p0.drop_first() && g == SpecFrame::RetireConnectionId(p0[0]),
    ensures
        rets_out(p0, f0, p1, f0.push(g)),
{
    reveal(rets_out);
    let f1 = f0.push(g);
    assert(f1.last() == g);
    assert forall|s: u64| #[trigger] retire_due(p0, f0, s) implies retire_due(p1, f1, s) by {
        if f0.contains(SpecFrame::RetireConnectionId(s)) {
            let i = choose|i: int| 0 <= i < f0.len() && f0[i] == SpecFrame::RetireConnectionId(s);
            assert(f1[i] == f0[i]);
        } else {
            let i = choose|i: int| 0 <= i < p0.len() && p0[i] == s;
            if p1 != p0 && i > 0 {
                assert(p1[i - 1] == s);
            } else if p1 != p0 {
                assert(f1[f0.len() as int] == SpecFrame::RetireConnectionId(s));
            }
        }
    }
}

pub(super) proof fn lemma_rets_trans(p0: Seq<u64>, f0: Seq<SpecFrame>, p1: Seq<u64>, f1: Seq<SpecFrame>, p2: Seq<u64>, f2: Seq<SpecFrame>)
    requires
        rets_out(p0, f0, p1, f1),
        rets_out(p1, f1, p2, f2),
    ensures
        rets_out(p0, f0, p2, f2),
{
    reveal(rets_out);
}

/// No packet joined, so none of those owed left.
pub(super) proof fn lemma_rets_idle(p0: Seq<u64>, p1: Seq<u64>, f: Seq<SpecFrame>)
    requires
        rets_out(p0, Seq::empty(), p1, Seq::empty()),
    ensures
        rets_out(p0, f, p1, f),
{
    reveal(rets_out);
    assert forall|s: u64| #[trigger] retire_due(p0, f, s) implies retire_due(p1, f, s) by {
        if p0.contains(s) {
            assert(retire_due(p0, Seq::empty(), s));
            assert(retire_due(p1, Seq::empty(), s));
        }
    }
}

/// Packet `v` joins the packets `s`: the retirements it took from those owed are in the datagram.
pub(super) proof fn lemma_rets_packet(p0: Seq<u64>, p1: Seq<u64>, s: Seq<SpecOutPacket>, v: SpecOutPacket)
    requires
        rets_out(p0, Seq::empty(), p1, v.frames),
    ensures
        rets_out(p0, sent_frames(s), p1, sent_frames(s.push(v))),
{
    reveal(rets_out);
    let (a, b) = (sent_frames(s), sent_frames(s.push(v)));
    assert(s.push(v).drop_last() =~= s);
    assert(b == a + v.frames);
    assert forall|x: u64| #[trigger] retire_due(p0, a, x) implies retire_due(p1, b, x) by {
        let r = SpecFrame::RetireConnectionId(x);
        if a.contains(r) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == r;
            assert(b[i] == r);
        } else {
            assert(retire_due(p0, Seq::empty(), x));
            assert(retire_due(p1, v.frames, x));
            if v.frames.contains(r) {
                let i = choose|i: int| 0 <= i < v.frames.len() && v.frames[i] == r;
                assert(b[a.len() + i] == r);
            }
        }
    }
}

/// Packet `p` of space `k` was built, or none: the NEW_CONNECTION_IDs sent went from `s0` to `s1` by its own, and only a
/// 1-RTT packet has any.
#[verifier::opaque]
pub open spec fn ids_added(k: PacketKind, s0: Seq<(u64, Seq<u8>)>, p: Option<SpecOutPacket>, s1: Seq<(u64, Seq<u8>)>) -> bool {
    &&& !(k is OneRtt) ==> s1 == s0
    &&& s1 == s0 + match p {
        Some(p) => ids_of(p.frames),
        None => Seq::empty(),
    }
}

/// `ids_out` over the packets `p0` and `p1`; only a 1-RTT packet of a connection left open (`may`) has any.
#[verifier::opaque]
pub open spec fn ids_stepped(may: bool, s0: Seq<(u64, Seq<u8>)>, p0: Seq<SpecOutPacket>, s1: Seq<(u64, Seq<u8>)>, p1: Seq<SpecOutPacket>) -> bool {
    &&& ids_out(s0, sent_frames(p0), s1, sent_frames(p1))
    &&& !may ==> s1 == s0
}

pub(super) proof fn lemma_added_none(k: PacketKind, s0: Seq<(u64, Seq<u8>)>, s1: Seq<(u64, Seq<u8>)>, s: Seq<SpecOutPacket>)
    requires
        ids_added(k, s0, None, s1),
    ensures
        forall|may: bool| ids_stepped(may, s0, s, s1, s),
{
    reveal(ids_added);
    reveal(ids_stepped);
    assert(s1 =~= s0);
    lemma_ids_out_refl(s0, sent_frames(s));
}

pub(super) proof fn lemma_added_some(k: PacketKind, s0: Seq<(u64, Seq<u8>)>, s1: Seq<(u64, Seq<u8>)>, s: Seq<SpecOutPacket>, v: SpecOutPacket)
    requires
        ids_added(k, s0, Some(v), s1),
    ensures
        ids_stepped(k is OneRtt, s0, s, s1, s.push(v)),
{
    reveal(ids_added);
    reveal(ids_stepped);
    lemma_ids_out_packet(s0, s, v);
}

/// Packets with the same frames.
pub(super) proof fn lemma_packets_frames_same(a: Seq<SpecOutPacket>, b: Seq<SpecOutPacket>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).frames == b[i].frames,
    ensures
        sent_frames(a) == sent_frames(b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[a.len() - 1].frames == b[b.len() - 1].frames);
        assert forall|i: int| 0 <= i < a.len() - 1 implies (#[trigger] a.drop_last()[i]).frames == b.drop_last()[i].frames by {
            assert(a[i].frames == b[i].frames);
        }
        lemma_packets_frames_same(a.drop_last(), b.drop_last());
    }
}

pub(super) proof fn lemma_packets_no_id(ps: Seq<SpecOutPacket>)
    requires
        forall|m: int| 0 <= m < ps.len() ==> no_new_id((#[trigger] ps[m]).frames),
    ensures
        ids_of(sent_frames(ps)).len() == 0,
    decreases ps.len(),
{
    if ps.len() > 0 {
        assert(no_new_id(ps[ps.len() - 1].frames));
        assert forall|m: int| 0 <= m < ps.len() - 1 implies no_new_id((#[trigger] ps.drop_last()[m]).frames) by {
            assert(no_new_id(ps[m].frames));
        }
        lemma_packets_no_id(ps.drop_last());
        lemma_ids_none(ps.last().frames);
        lemma_ids_cat(sent_frames(ps.drop_last()), ps.last().frames);
    }
}

/// A PATH datagram and a CONNECTION_CLOSE one carry no NEW_CONNECTION_ID.
pub(super) proof fn lemma_own_no_id(d: SpecOutDatagram)
    requires
        only_path_frames(d) || only_close(d),
    ensures
        ids_of(sent_frames(d.packets)).len() == 0,
{
    assert forall|m: int| 0 <= m < d.packets.len() implies no_new_id((#[trigger] d.packets[m]).frames) by {
        assert forall|j: int| 0 <= j < d.packets[m].frames.len() implies !(#[trigger] d.packets[m].frames[j] is NewConnectionId) by {}
    }
    lemma_packets_no_id(d.packets);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  The HANDSHAKE_DONE frame MUST be retransmitted until it is
//#    acknowledged.
/// What a report of an acknowledged or lost record does to HANDSHAKE_DONE's state: an owed frame stays owed unless a copy
/// of it was acknowledged, a sent one is sent, lost (owed again) or acknowledged, an acknowledged one stays so.
pub open spec fn done_kept(o: HsDone, c: HsDone) -> bool {
    match o {
        HsDone::No => true,
        // The send-only 1-RTT level stays open (half_rtt.rs).
        HsDone::Early => !(c is No),
        HsDone::Pending => c is Pending || c is Acked,
        HsDone::Sent => !(c is No),
        HsDone::Acked => c is Acked,
    }
}

/// One of `fs`'s first `n` descriptors is a HANDSHAKE_DONE.
#[verifier::opaque]
pub open spec fn done_rec_to(fs: Seq<RecFrame>, n: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] fs[i] is HandshakeDone
}

/// A record of frames `fs` carried HANDSHAKE_DONE.
pub open spec fn done_rec(fs: Seq<RecFrame>) -> bool {
    done_rec_to(fs, fs.len() as int)
}

pub(super) proof fn lemma_done_rec_step(fs: Seq<RecFrame>, n: int)
    requires
        0 <= n < fs.len(),
    ensures
        !done_rec_to(fs, 0),
        done_rec_to(fs, n + 1) == (done_rec_to(fs, n) || fs[n] is HandshakeDone),
{
    reveal(done_rec_to);
    if done_rec_to(fs, n) {
        let i = choose|i: int| 0 <= i < n && #[trigger] fs[i] is HandshakeDone;
        assert(0 <= i < n + 1 && fs[i] is HandshakeDone);
    }
}

/// HANDSHAKE_DONE's state once the recovery reports record `r` (lost or acknowledged; none: as it was): a record that
/// carried the frame owes it again when lost, unless a copy was acknowledged, and ends it when acknowledged.
pub open spec fn done_report(o: HsDone, r: Option<(bool, SpecRecord)>) -> HsDone {
    match r {
        Some((lost, rec)) if done_rec(rec.frames) => if lost && !(o is Acked) {
            HsDone::Pending
        } else {
            HsDone::Acked
        },
        _ => o,
    }
}

/// The recovery holds a record that carried HANDSHAKE_DONE, acknowledged by the peer's ACK (RFC 9002 A.7) and not yet
/// reported to the connection.
#[verifier::opaque]
pub open spec fn acked_done(v: Option<SpecRecovery>) -> bool {
    v matches Some(v) && exists|i: int, j: int|
        0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].next <= j < v.backlog[i].records.len()
            && done_rec((#[trigger] v.backlog[i].records[j]).frames)
}

/// Record `j` of batch `i` is an `acked_done`.
pub(super) proof fn lemma_acked_at(v: SpecRecovery, i: int, j: int)
    requires
        0 <= i < v.backlog.len(),
        !v.backlog[i].lost,
        v.backlog[i].next <= j < v.backlog[i].records.len(),
        done_rec(v.backlog[i].records[j].frames),
    ensures
        acked_done(Some(v)),
{
    reveal(acked_done);
    let w = Some(v);
    assert(w->Some_0.backlog[i].records[j] == v.backlog[i].records[j]);
}

/// The batch and record of an `acked_done`.
pub(super) proof fn lemma_acked_where(v: SpecRecovery) -> (r: (int, int))
    requires
        acked_done(Some(v)),
    ensures
        0 <= r.0 < v.backlog.len(),
        !v.backlog[r.0].lost,
        v.backlog[r.0].next <= r.1 < v.backlog[r.0].records.len(),
        done_rec(v.backlog[r.0].records[r.1].frames),
{
    reveal(acked_done);
    choose|i: int, j: int|
        0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].next <= j < v.backlog[i].records.len()
            && done_rec((#[trigger] v.backlog[i].records[j]).frames)
}

/// HANDSHAKE_DONE's state across some reports out of recovery `v`: as it was, a sent one lost (owed again), or one
/// acknowledged by a record `v` held that carried it; or, before any, the level that will carry it opened.
pub open spec fn done_moved(v: Option<SpecRecovery>, o: HsDone, c: HsDone) -> bool {
    ||| c == o
    ||| c is Pending && !(o is Acked)
    // The send-only 1-RTT level opened (half_rtt.rs): nothing owed before or after.
    ||| c is Early && o is No
    ||| c is Acked && acked_done(v)
}

/// `done_sent`, with the evidence for an acknowledged one: `done_moved`, or sent in `d` and not acknowledged before.
pub open spec fn done_polled(v: Option<SpecRecovery>, o: HsDone, c: HsDone, d: SpecOutDatagram) -> bool {
    done_moved(v, o, c) || (c is Sent && !(o is Acked) && frame_in_datagram(d, SpecFrame::HandshakeDone))
}

/// `poll_transmit`'s on a sent `d`: an owed HANDSHAKE_DONE stays owed or acknowledged, or counts as sent with the frame in `d`.
pub open spec fn done_sent(o: HsDone, c: HsDone, d: SpecOutDatagram) -> bool {
    done_kept(o, c) || (c is Sent && frame_in_datagram(d, SpecFrame::HandshakeDone))
}

pub(super) open spec fn polled_in_packet(polled: Seq<SpecFrame>, p: SpecOutPacket) -> bool {
    in_tail(polled, p.frames, 0)
}

/// `n` is `pn_encode_len`'s answer: 4 bytes, when they cover the range (a constant, RFC 9001 §9.5).
pub(super) open spec fn min_pn_len(pn: u64, la: Option<u64>, n: nat) -> bool {
    &&& n == 4
    &&& pn_len_ok(pn, la, 4)
}

/// The frames so far: sendable in space `k`, ack-eliciting from `base` on, and with `left` bytes
/// still within `room`.
pub(super) open spec fn tx_frames(sf: Seq<SpecFrame>, k: PacketKind, base: int, left: nat, room: nat) -> bool {
    &&& tx_sized(sf, k, base, left, room)
    &&& data_frames(sf)
}

/// The same less `data_frames`: a close's packet too.
pub(super) open spec fn tx_sized(sf: Seq<SpecFrame>, k: PacketKind, base: int, left: nat, room: nat) -> bool {
    &&& 0 <= base <= sf.len()
    &&& frames_sendable(sf, k)
    &&& forall|i: int| base <= i < sf.len() ==> ack_eliciting(spec_frame_type(#[trigger] sf[i]))
    &&& spec_frames_bytes(sf).len() + left <= room
    // D19: every frame of the packet, ACK included, fits one record's descriptors.
    &&& sf.len() <= crate::sent::MAX_REC_FRAMES
    // This server's TLS writes nothing at the 1-RTT level.
    &&& k is OneRtt ==> forall|i: int| 0 <= i < sf.len() ==> !(#[trigger] sf[i] is Crypto)
}

/// No PATH_CHALLENGE or PATH_RESPONSE: `build_path_datagram` is their only sender.
pub(super) open spec fn no_path_frames(sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> !(#[trigger] sf[i] is PathChallenge) && !(sf[i] is PathResponse)
}

/// Nor a CONNECTION_CLOSE, which `build_close` alone sends (RFC 9000 §10.2: of a connection that is closing).
pub(super) open spec fn data_frames(sf: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> !(#[trigger] sf[i] is PathChallenge) && !(sf[i] is PathResponse) && !(sf[i] is ConnectionClose)
}

/// The frames of a packet of a connection that is open, or is closing.
pub(super) open spec fn phase_frames(open: bool, sf: Seq<SpecFrame>) -> bool {
    if open { data_frames(sf) } else { no_path_frames(sf) }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# A packet with a short header does not include a length,
//# so it can only be the last packet included in a UDP datagram.
/// A 1-RTT packet is the last of the datagram `s`.
pub open spec fn one_rtt_last(s: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < s.len() - 1 ==> !((#[trigger] s[i]).kind is OneRtt)
}

/// The datagram `s` has at most one packet of each level.
#[verifier::opaque]
pub open spec fn one_a_level(s: Seq<SpecOutPacket>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).kind != (#[trigger] s[j]).kind
}

/// No packet of `d` closes the connection.
pub open spec fn no_close(d: SpecOutDatagram) -> bool {
    forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !(#[trigger] d.packets[i].frames[j] is ConnectionClose)
}

pub(super) open spec fn extends(a: Seq<SpecFrame>, b: Seq<SpecFrame>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

/// `f` is in `sf`, from `base` on.
pub open spec fn frame_from(sf: Seq<SpecFrame>, f: SpecFrame, base: int) -> bool {
    exists|j: int| base <= j < sf.len() && #[trigger] sf[j] == f
}

/// `polled`'s stream frames are the last ones of `sf`, all from `base` on, and no other frame of `sf` is a STREAM-layer
/// frame. A HANDSHAKE_DONE in `polled` is in `sf` too.
pub open spec fn in_tail(polled: Seq<SpecFrame>, sf: Seq<SpecFrame>, base: int) -> bool {
    let q = polled_streams(polled);
    let n = sf.len() - q.len();
    &&& 0 <= n && base <= n
    &&& sf.skip(n) == q
    &&& forall|i: int| 0 <= i < n ==> !is_stream_layer_frame(#[trigger] sf[i])
    &&& polled.len() > 0 && polled[0] is HandshakeDone ==> frame_from(sf, SpecFrame::HandshakeDone, base)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.3
//# A receiver can discard unacknowledged ACK
//# Ranges to limit ACK frame size, at the cost of increased
//# retransmissions from the sender.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# Spuriously declaring packets as lost leads to unnecessary
//# retransmissions
/// `a` is the frame for every range `r` remembers, and reports only what it has seen. Every ACK we send is sound
/// (`Connection::commit_space_packet_b` requires `ack_ok`, so this, of each packet it sends): it acknowledges only
/// packet numbers this space processed (`seen`, which forgetting a range never shrinks). The ranges `RecvPns` forgets
/// past `MAX_ACK_RANGES` are only left out, so the peer never drops a packet we did not get; at worst it declares one
/// we got lost and retransmits its frames (RFC 9002 §6.1), the cost §13.2.3 names, and those frames arrive in new
/// packet numbers, above the floor (`RecvPns`'s refused minimum only rises).
pub(super) open spec fn ack_full(a: SpecAck, r: RecvPns) -> bool {
    &&& a.ranges.len() + 1 == r.range_count()
    &&& exists|d: u64| a == #[trigger] r.ack_candidate(a.ranges.len() as nat, d)
    &&& forall|pn: u64| #[trigger] ack_contains(a, pn) ==> r.seen().contains(pn)
}

/// An ACK comes first and only first, and is `ack_full`.
pub(super) open spec fn ack_ok(sf: Seq<SpecFrame>, r: RecvPns) -> bool {
    forall|i: int|
        0 <= i < sf.len() ==> (#[trigger] sf[i] matches SpecFrame::Ack(a) ==> i == 0 && ack_full(a, r))
}

/// `s` is `pns_ok`, and above everything in `log`.
pub open spec fn pns_fresh(log: Seq<u64>, s: Seq<u64>, next: u64) -> bool {
    &&& pns_ok(s, next)
    &&& forall|i: int, j: int| 0 <= i < log.len() && 0 <= j < s.len() ==> #[trigger] log[i] < #[trigger] s[j]
}

/// `RecvPns::ack_deadline`'s ensures as a test: an ACK-only packet may go, and its ACK is due.
pub(super) open spec fn ack_is_due(r: RecvPns, max_ack_delay_us: u64, now: u64) -> bool {
    &&& r.ack_only_allowed_spec()
    &&& r.eliciting_since_ack() > 0
    &&& now >= match r.kind_spec() {
        PacketKind::OneRtt => if r.eliciting_since_ack() >= 2 || r.ack_blocked() {
            r.first_unacked()->0 as int
        } else if r.first_unacked()->0 + max_ack_delay_us > u64::MAX {
            u64::MAX as int
        } else {
            r.first_unacked()->0 + max_ack_delay_us
        },
        _ => r.first_unacked()->0 as int,
    }
}

/// `s` is every packet number from `low` up to `next`, once each and in order: none is skipped.
pub open spec fn pns_built(s: Seq<u64>, low: u64, next: u64) -> bool {
    &&& s.len() == next - low
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == low + i
}

/// Every retransmittable frame of `frames` is in the record's `rec`.
pub(super) open spec fn records(rec: Seq<SpecFrame>, frames: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < frames.len() && retransmittable(#[trigger] frames[j]) ==> frame_from(rec, frames[j], 0)
}

/// `s` is `o` with one record pushed: `p`'s, holding its retransmittable frames.
pub(super) open spec fn recorded(o: Seq<SentPacket>, s: Seq<SentPacket>, p: SpecOutPacket) -> bool {
    &&& s.len() == o.len() + 1
    &&& s.drop_last() == o
    &&& s.last().pn == p.pn
    &&& records(s.last()@.frames, p.frames)
}

/// A record keeps these (3d D5).
pub open spec fn retransmittable(f: SpecFrame) -> bool {
    !(f is Padding || f is Ping || f is Ack || f is ConnectionClose || f is PathChallenge
        || f is PathResponse)
}

/// The room arithmetic: a packet whose frames fit `room`, with sample padding, against `hdr` bytes
/// of header (`header_bytes_spec`, whose 2-byte Length bounds the real one).
pub(super) proof fn lemma_room(p: SpecOutPacket, room: nat, hdr: nat)
    requires
        out_packet_sized(p),
        frames_len(p) <= room,
        p.padding <= 3,
        hdr == match p.kind {
            PacketKind::OneRtt => 1 + p.dcid.len(),
            PacketKind::Initial => 7 + p.dcid.len() + p.scid.len() + 1 + 2,
            PacketKind::Handshake => 7 + p.dcid.len() + p.scid.len() + 2,
        },
    ensures
        out_packet_len(p) <= room + hdr + p.pn_len + AEAD_TAG_LEN + 3,
{
}

pub(super) proof fn lemma_tx_push(sf: Seq<SpecFrame>, f: SpecFrame, k: PacketKind, base: int, left: nat, room: nat, left2: nat)
    requires
        tx_frames(sf, k, base, left, room),
        frame_wf(f),
        frame_permitted(spec_frame_type(f), k),
        ack_eliciting(spec_frame_type(f)),
        !(f is PathChallenge) && !(f is PathResponse),
        k is OneRtt ==> !(f is Crypto),
        sf.len() < crate::sent::MAX_REC_FRAMES,
        left2 + spec_frame_bytes(f).len() <= left,
    ensures
        tx_frames(sf.push(f), k, base, left2, room),
        extends(sf, sf.push(f)),
{
    lemma_frames_bytes_push(sf, f);
    let s2 = sf.push(f);
    assert forall|i: int| 0 <= i < s2.len() implies frame_wf(#[trigger] s2[i]) && frame_permitted(
        spec_frame_type(s2[i]),
        k,
    ) by {
        if i < sf.len() {
            assert(s2[i] == sf[i]);
        }
    }
    assert forall|i: int| 0 <= i < s2.len() implies !(#[trigger] s2[i] is PathChallenge) && !(s2[i] is PathResponse) by {
        if i < sf.len() {
            assert(s2[i] == sf[i]);
        }
    }
    assert forall|i: int| k is OneRtt && 0 <= i < s2.len() implies !(#[trigger] s2[i] is Crypto) by {
        if i < sf.len() {
            assert(s2[i] == sf[i]);
        }
    }
    assert forall|i: int| base <= i < s2.len() implies ack_eliciting(spec_frame_type(#[trigger] s2[i])) by {
        if i < sf.len() {
            assert(s2[i] == sf[i]);
        }
    }
}

pub(super) proof fn lemma_frames_bytes_append(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        spec_frames_bytes(a + b).len() == spec_frames_bytes(a).len() + spec_frames_bytes(b).len(),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let l = b.last();
        let d = b.drop_last();
        assert(a + b =~= (a + d).push(l));
        assert(b =~= d.push(l));
        lemma_frames_bytes_push(a + d, l);
        lemma_frames_bytes_push(d, l);
        lemma_frames_bytes_append(a, d);
    }
}

/// A frame `poll_frames` returned elicits an ACK.
pub(super) proof fn lemma_polled_eliciting(s: Streams, f: SpecFrame)
    requires
        polled_rule(s, f),
    ensures
        ack_eliciting(spec_frame_type(f)),
{
    if let SpecFrame::Stream { offset, fin, .. } = f {
        lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
    }
}

/// P9: the streams' polled frames hold no HANDSHAKE_DONE.
pub(super) proof fn lemma_polled_no_hd(s0: Streams, out0: Seq<Frame>, out1: Seq<Frame>)
    requires
        out1.len() >= out0.len(),
        out1.subrange(0, out0.len() as int) == out0,
        forall|k: int| 0 <= k < out1.len() - out0.len() ==> polled_rule(s0, (#[trigger] out1.skip(out0.len() as int)[k])@),
    ensures
        hd_ok(frames_view(out0), false) ==> hd_ok(frames_view(out1), false),
{
    let (a, b) = (frames_view(out0), frames_view(out1));
    let new = out1.skip(out0.len() as int);
    assert forall|i: int| hd_ok(a, false) && 0 <= i < b.len() implies !(#[trigger] b[i] is HandshakeDone) by {
        if i < a.len() {
            assert(out1.subrange(0, out0.len() as int)[i] == out1[i]);
            assert(b[i] == a[i]);
        } else {
            assert(new[i - out0.len()]@ == b[i]);
            assert(polled_rule(s0, new[i - out0.len()]@));
        }
    }
}

/// One frame `frame_of` accepts joins `a`.
pub(super) proof fn lemma_crypto_push(a: Seq<SpecFrame>, b: Seq<SpecFrame>, k: PacketKind, w: SpecTlsOut)
    requires
        extends(a, b),
        b.len() == a.len() + 1,
        frame_of(b.last(), k, w),
    ensures
        crypto_of(a, k, w) ==> crypto_of(b, k, w),
{
    if crypto_of(a, k, w) {
        assert forall|j: int| 0 <= j < b.len() implies frame_of(#[trigger] b[j], k, w) by {
            if j < a.len() {
                assert(b[j] == a[j]);
                assert(frame_of(a[j], k, w));
            }
        }
    }
}

/// Polled frames are the streams': none is a CRYPTO or a NEW_CONNECTION_ID frame.
pub(super) proof fn lemma_polled_frames(s0: Streams, out0: Seq<Frame>, out1: Seq<Frame>, w: SpecTlsOut)
    requires
        out1.len() >= out0.len(),
        out1.subrange(0, out0.len() as int) == out0,
        forall|k: int| 0 <= k < out1.skip(out0.len() as int).len() ==> polled_rule(s0, (#[trigger] out1.skip(out0.len() as int)[k])@),
    ensures
        crypto_of(frames_view(out0), PacketKind::OneRtt, w) ==> crypto_of(frames_view(out1), PacketKind::OneRtt, w),
        forall|g: Seq<Seq<u8>>| frames_drawn(g, frames_view(out0)) ==> #[trigger] frames_drawn(g, frames_view(out1)),
{
    let (a, b, n) = (frames_view(out0), frames_view(out1), out0.len() as int);
    if crypto_of(a, PacketKind::OneRtt, w) {
        assert forall|j: int| 0 <= j < b.len() implies frame_of(#[trigger] b[j], PacketKind::OneRtt, w) by {
            if j < n {
                assert(out1.subrange(0, n)[j] == out1[j]);
                assert(a[j] == b[j]);
                assert(frame_of(a[j], PacketKind::OneRtt, w));
            } else {
                assert(polled_rule(s0, out1.skip(n)[j - n]@));
            }
        }
    }
    assert forall|g: Seq<Seq<u8>>| frames_drawn(g, a) implies #[trigger] frames_drawn(g, b) by {
        assert forall|j: int| 0 <= j < b.len() implies frame_drawn(g, #[trigger] b[j]) by {
            if j < n {
                assert(out1.subrange(0, n)[j] == out1[j]);
                assert(a[j] == b[j]);
            } else {
                assert(polled_rule(s0, out1.skip(n)[j - n]@));
            }
        }
    }
}

/// `tx_frames` after `poll_frames`, which appended `out1.skip(out0.len())`.
pub(super) proof fn lemma_polled(s0: Streams, out0: Seq<Frame>, out1: Seq<Frame>, base: int, left: nat, room: nat)
    requires
        tx_frames(frames_view(out0), PacketKind::OneRtt, base, left, room),
        ({
            let new = out1.skip(out0.len() as int);
            &&& out1.len() >= out0.len()
            &&& out1.subrange(0, out0.len() as int) == out0
            &&& frames_sendable(frames_view(new), PacketKind::OneRtt)
            &&& spec_frames_bytes(frames_view(new)).len() <= left
            &&& forall|k: int| 0 <= k < new.len() ==> polled_rule(s0, (#[trigger] new[k])@)
        }),
        out1.len() <= crate::sent::MAX_REC_FRAMES,
    ensures
        tx_frames(frames_view(out1), PacketKind::OneRtt, base, 0, room),
        extends(frames_view(out0), frames_view(out1)),
        out1.len() == out0.len() ==> out1 == out0,
{
    let n = out0.len() as int;
    let new = out1.skip(n);
    let v0 = frames_view(out0);
    let v1 = frames_view(out1);
    let vn = frames_view(new);
    assert(out1 =~= out0 + new) by {
        assert forall|i: int| 0 <= i < n implies out1[i] == out0[i] by {
            assert(out1.subrange(0, n)[i] == out1[i]);
        }
    }
    assert(v1 =~= v0 + vn);
    lemma_frames_bytes_append(v0, vn);
    assert forall|i: int| 0 <= i < v1.len() implies frame_wf(#[trigger] v1[i]) && frame_permitted(
        spec_frame_type(v1[i]),
        PacketKind::OneRtt,
    ) by {
        if i < n {
            assert(v1[i] == v0[i]);
        } else {
            assert(v1[i] == vn[i - n]);
        }
    }
    assert forall|i: int| 0 <= i < v1.len() implies !(#[trigger] v1[i] is PathChallenge) && !(v1[i] is PathResponse) by {
        if i < n {
            assert(v1[i] == v0[i]);
        } else {
            assert(v1[i] == vn[i - n]);
            assert(polled_rule(s0, new[i - n]@));
        }
    }
    assert forall|i: int| base <= i < v1.len() implies ack_eliciting(spec_frame_type(#[trigger] v1[i])) by {
        if i < n {
            assert(v1[i] == v0[i]);
        } else {
            assert(v1[i] == vn[i - n]);
            assert(polled_rule(s0, new[i - n]@));
            lemma_polled_eliciting(s0, v1[i]);
        }
    }
    assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v1[i] == v0[i] by {}
}

/// `in_tail` from a later base holds from an earlier one.
pub(super) proof fn lemma_in_tail_lower(polled: Seq<SpecFrame>, sf: Seq<SpecFrame>, b1: int, b0: int)
    requires
        b0 <= b1,
        in_tail(polled, sf, b1),
    ensures
        in_tail(polled, sf, b0),
{
}

/// The frames past `sf0` were polled, after `p0`: nothing, or `sf0`'s HANDSHAKE_DONE.
pub(super) proof fn lemma_in_tail(p0: Seq<SpecFrame>, sf0: Seq<SpecFrame>, sf: Seq<SpecFrame>, base: int)
    requires
        0 <= base <= sf0.len(),
        extends(sf0, sf),
        plain_frames(sf0),
        p0.len() == 0 || (p0 == Seq::<SpecFrame>::empty().push(SpecFrame::HandshakeDone) && base < sf0.len() && sf0[base] is HandshakeDone),
    ensures
        in_tail(p0 + sf.skip(sf0.len() as int), sf, base),
{
    let t = sf.skip(sf0.len() as int);
    let p = p0 + t;
    assert forall|i: int| 0 <= i < sf0.len() implies !is_stream_layer_frame(#[trigger] sf[i]) by {
        assert(sf[i] == sf0[i]);
    }
    if p0.len() > 0 {
        assert(p.skip(1) =~= t);
        assert(sf[base] == SpecFrame::HandshakeDone);
    } else {
        assert(p =~= t);
        if t.len() > 0 && t[0] is HandshakeDone {
            assert(sf[sf0.len() as int] == t[0]);
            assert(sf.skip(sf0.len() as int + 1) =~= p.skip(1));
        }
    }
}

/// Nothing polled, and no STREAM-layer frame.
pub(super) proof fn lemma_in_tail_none(polled: Seq<SpecFrame>, sf: Seq<SpecFrame>, base: int)
    requires
        polled.len() == 0,
        base <= sf.len(),
        plain_frames(sf),
    ensures
        in_tail(polled, sf, base),
{
    assert(sf.skip(sf.len() as int) =~= polled);
}

/// A datagram without a STREAM-layer frame, nothing polled.
pub(super) proof fn lemma_placed_none(polled: Seq<SpecFrame>, d: SpecOutDatagram)
    requires
        polled.len() == 0,
        forall|m: int| 0 <= m < d.packets.len() ==> plain_frames((#[trigger] d.packets[m]).frames),
    ensures
        polled_placed(polled, d),
{
    if d.packets.len() > 0 {
        lemma_in_tail_none(polled, d.packets[d.packets.len() - 1].frames, 0);
    }
}

/// A PATH datagram and a CONNECTION_CLOSE one carry nothing polled.
pub(super) proof fn lemma_placed_own(polled: Seq<SpecFrame>, d: SpecOutDatagram)
    requires
        polled.len() == 0,
        only_path_frames(d) || only_close(d),
    ensures
        polled_placed(polled, d),
{
    assert forall|m: int| 0 <= m < d.packets.len() implies plain_frames((#[trigger] d.packets[m]).frames) by {
        assert forall|j: int| 0 <= j < d.packets[m].frames.len() implies !is_stream_layer_frame(#[trigger] d.packets[m].frames[j]) by {}
    }
    lemma_placed_none(polled, d);
}

/// A packet's first frames: an ACK (`sf0`), then a PING if `sf` has one more.
pub(super) proof fn lemma_plain_start(sf0: Seq<SpecFrame>, sf: Seq<SpecFrame>)
    requires
        sf0.len() <= 1,
        sf0.len() == 1 ==> sf0[0] is Ack,
        extends(sf0, sf),
        sf.len() <= sf0.len() + 1,
        sf.len() == sf0.len() + 1 ==> sf.last() is Ping,
    ensures
        plain_frames(sf),
        no_new_id(sf),
{
}

/// With nothing past `n`, nothing was polled.
pub(super) proof fn lemma_polled_empty(polled: Seq<SpecFrame>, sf: Seq<SpecFrame>, n: int)
    requires
        in_tail(polled, sf, n),
    ensures
        sf.len() as int <= n ==> polled.len() == 0,
{
}

/// `is_ack_eliciting`'s answer, for frames with an ACK before `n` and only ack-eliciting ones after.
pub(super) proof fn lemma_eliciting(fs: Seq<Frame>, n: int)
    requires
        0 <= n <= fs.len(),
        forall|i: int| 0 <= i < n ==> !ack_eliciting(spec_frame_type(#[trigger] frames_view(fs)[i])),
        forall|i: int| n <= i < fs.len() ==> ack_eliciting(spec_frame_type(#[trigger] frames_view(fs)[i])),
    ensures
        (exists|i: int| 0 <= i < fs.len() && ack_eliciting(spec_frame_type(#[trigger] fs[i]@))) == (fs.len() > n),
        (exists|i: int|
            0 <= i < frames_view(fs).len() && ack_eliciting(spec_frame_type(#[trigger] frames_view(fs)[i])))
            == (fs.len() > n),
{
    let v = frames_view(fs);
    if fs.len() > n {
        assert(v[n] == fs[n]@);
        assert(ack_eliciting(spec_frame_type(fs[n]@)));
        assert(ack_eliciting(spec_frame_type(v[n])));
    } else {
        assert forall|i: int| 0 <= i < fs.len() implies !ack_eliciting(spec_frame_type(#[trigger] fs[i]@)) by {
            assert(v[i] == fs[i]@);
        }
    }
}

pub(super) proof fn lemma_ack_ok_extends(a: Seq<SpecFrame>, b: Seq<SpecFrame>, r: RecvPns, k: PacketKind, room: nat)
    requires
        ack_ok(a, r),
        extends(a, b),
        tx_frames(b, k, a.len() as int, 0, room),
    ensures
        ack_ok(b, r),
{
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i] matches SpecFrame::Ack(x) ==> i == 0
        && ack_full(x, r)) by {
        if i >= a.len() {
            assert(ack_eliciting(spec_frame_type(b[i])));
        } else {
            assert(b[i] == a[i]);
        }
    }
}

/// What follows a packet's leading frames is no ACK.
pub(super) proof fn lemma_no_more_acks(a: Seq<SpecFrame>, b: Seq<SpecFrame>, k: PacketKind, room: nat)
    requires
        extends(a, b),
        tx_frames(b, k, a.len() as int, 0, room),
    ensures
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
        forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Ack),
{
    assert forall|i: int| a.len() <= i < b.len() implies !(#[trigger] b[i] is Ack) by {
        assert(ack_eliciting(spec_frame_type(b[i])));
    }
}

/// §13.2.1: the full frame reports every ack-eliciting packet number not yet reported.
pub(super) proof fn lemma_ack_reports(a: SpecAck, r: RecvPns)
    requires
        r.wf(),
        ack_full(a, r),
    ensures
        forall|u: u64| #[trigger] r.unreported().contains(u) ==> ack_contains(a, u),
{
    assert forall|u: u64| #[trigger] r.unreported().contains(u) implies ack_contains(a, u) by {
        let d = choose|d: u64| a == #[trigger] r.ack_candidate(a.ranges.len() as nat, d);
        r.lemma_unreported_acked(u, d);
        assert((r.range_count() - 1) as nat == a.ranges.len() as nat);
    }
}

/// A CONNECTION_CLOSE's bytes, at most: a 64-byte reason under `lemma_close_len`.
#[allow(dead_code)]
pub(super) const CLOSE_FRAME_MAX: usize = 83;

/// A close's packet, at most: `CLOSE_FRAME_MAX`, a 40-byte header and 4-byte number, and what `lemma_room`
/// adds. Two of them fit `MAX_DATAGRAM`.
#[allow(dead_code)]
pub(super) const CLOSE_PACKET_MAX: usize = 146;

/// The longest datagram of closes: an Initial and a Handshake packet, or a 1-RTT one (`close_spaces`).
pub const CLOSE_DATAGRAM_MAX: u64 = 292;

/// A datagram of nothing but CONNECTION_CLOSE passes P2 and P17.
pub(super) proof fn lemma_only_close(d: SpecOutDatagram)
    requires
        only_close(d),
    ensures
        initial_padded(d),
        mtu_failed_frames(d),
{
    if has_eliciting_initial(d.packets) {
        let (a, b) = choose|a: int, b: int|
            0 <= a < d.packets.len() && d.packets[a].kind is Initial && 0 <= b < d.packets[a].frames.len()
                && ack_eliciting(spec_frame_type(#[trigger] d.packets[a].frames[b]));
        assert(d.packets[a].frames[b] is ConnectionClose);
    }
    assert forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() implies {
        &&& #[trigger] d.packets[i].frames[j] is PathChallenge || d.packets[i].frames[j] is PathResponse
            || d.packets[i].frames[j] is Padding || d.packets[i].frames[j] is ConnectionClose
        &&& d.packets[i].frames[j] is PathResponse ==> out_datagram_len(d) == 1200
    } by {
        assert(d.packets[i].frames[j] is ConnectionClose);
    }
}

/// Padding changes no packet number.
pub(super) proof fn lemma_pns_padded(s: Seq<SpecOutPacket>, i: int, x: nat, k: PacketKind)
    requires
        0 <= i < s.len(),
    ensures
        packets_pns(s.update(i, padded(s[i], x)), k) == packets_pns(s, k),
    decreases s.len(),
{
    let u = s.update(i, padded(s[i], x));
    if i == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
    } else {
        assert(u.drop_last() =~= s.drop_last().update(i, padded(s[i], x)));
        assert(s.drop_last()[i] == s[i]);
        lemma_pns_padded(s.drop_last(), i, x, k);
    }
}

/// `spec_frame_bytes` of a CONNECTION_CLOSE with a reason of at most 64 bytes.
pub(super) proof fn lemma_close_len(f: SpecFrame)
    requires
        frame_wf(f),
        f matches SpecFrame::ConnectionClose { reason, .. } && reason.len() <= 64,
    ensures
        3 <= spec_frame_bytes(f).len() <= CLOSE_FRAME_MAX,
{
    if let SpecFrame::ConnectionClose { app, error_code, frame_type, reason } = f {
        theorem_serialize_matches_rfc(spec_frame_type(f));
        theorem_serialize_matches_rfc(error_code);
        theorem_serialize_matches_rfc(frame_type);
        theorem_serialize_matches_rfc(reason.len() as u64);
    }
}

/// `log + d` is still `pns_ok`, for `d` above everything logged.
pub(super) proof fn lemma_pn_step(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, k: PacketKind, next: u64)
    requires
        pns_ok(log_pns(log, k), next),
        pns_fresh(log_pns(log, k), packets_pns(d.packets, k), next),
    ensures
        pns_ok(log_pns(log.push(d), k), next),
{
    let l = log.push(d);
    assert(l.drop_last() =~= log);
    assert(l.last() == d);
    let a = log_pns(log, k);
    let b = packets_pns(d.packets, k);
    let c = a + b;
    assert(log_pns(l, k) == c);
    assert forall|i: int, j: int| 0 <= i < j < c.len() implies #[trigger] c[i] < #[trigger] c[j] by {
        if j < a.len() {
            assert(c[i] == a[i] && c[j] == a[j]);
        } else if i < a.len() {
            assert(c[i] == a[i] && c[j] == b[j - a.len()]);
        } else {
            assert(c[i] == b[i - a.len()] && c[j] == b[j - a.len()]);
        }
    }
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] < next by {
        if i < a.len() {
            assert(c[i] == a[i]);
        } else {
            assert(c[i] == b[i - a.len()]);
        }
    }
}

// Measures a frame by serializing it into a scratch buffer, one small frame per call (a constant bound per frame).
/// The frame's encoded length.
pub(super) fn frame_len(f: &Frame, Tracked(bud): Tracked<&mut Budget>) -> (n: usize)
    requires
        frame_wf(f@),
    ensures
        final(bud).asked() == old(bud).asked() + scratch(spec_frame_bytes(f@).len()),
        final(bud).n() == old(bud).n(),
        n == spec_frame_bytes(f@).len(),
{
    let mut buf: Vec<u8> = Vec::new();
    proof { Budget::ask(bud, scratch(spec_frame_bytes(f@).len())); }
    serialize_frame(f, &mut buf);
    assert(buf@ =~= spec_frame_bytes(f@));
    buf.len()
}

/// `add_space_packet`'s push of packet `v` (space `k`) after `s`: every packet measurable, the polled frames placed,
/// and `pad` the Initial-elicits flag (split from it for the rlimit).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_space_pushed(
    s: Seq<SpecOutPacket>,
    v: SpecOutPacket,
    d: SpecOutDatagram,
    polled: Seq<SpecFrame>,
    pad0: bool,
    pad1: bool,
    k: PacketKind,
    eliciting: bool,
)
    requires
        d.packets == s.push(v),
        forall|i: int| 0 <= i < s.len() ==> out_packet_sized(#[trigger] s[i]),
        out_packet_sized(v),
        v.kind == k,
        in_tail(polled, v.frames, 0),
        forall|m: int| 0 <= m < s.len() ==> plain_frames((#[trigger] s[m]).frames),
        eliciting == exists|i: int| 0 <= i < v.frames.len() && ack_eliciting(spec_frame_type(#[trigger] v.frames[i])),
        pad0 == has_eliciting_initial(s),
        pad1 == (pad0 || (k is Initial && eliciting)),
    ensures
        forall|i: int| 0 <= i < d.packets.len() ==> out_packet_sized(#[trigger] d.packets[i]),
        polled_placed(polled, d),
        has_eliciting_initial(d.packets) == pad1,
{
    let s2 = d.packets;
    assert forall|i: int| 0 <= i < s2.len() implies out_packet_sized(#[trigger] s2[i]) by {
        if i < s.len() {
            assert(s2[i] == s[i]);
        }
    }
    assert forall|m: int| 0 <= m < s2.len() - 1 implies plain_frames((#[trigger] s2[m]).frames) by {
        assert(s2[m] == s[m]);
    }
    assert(s2[s2.len() - 1] == v);
    if eliciting && k is Initial {
        let m = choose|m: int| 0 <= m < v.frames.len() && ack_eliciting(spec_frame_type(#[trigger] v.frames[m]));
        assert(s2[s.len() as int].frames[m] == v.frames[m]);
    }
    if has_eliciting_initial(s2) {
        let (a, b) = choose|a: int, b: int|
            0 <= a < s2.len() && s2[a].kind is Initial && 0 <= b < s2[a].frames.len() && ack_eliciting(
                spec_frame_type(#[trigger] s2[a].frames[b]),
            );
        if a == s.len() {
            assert(s2[a].frames[b] == v.frames[b]);
        } else {
            assert(s2[a] == s[a]);
        }
    }
    if has_eliciting_initial(s) {
        let (a, b) = choose|a: int, b: int|
            0 <= a < s.len() && s[a].kind is Initial && 0 <= b < s[a].frames.len() && ack_eliciting(
                spec_frame_type(#[trigger] s[a].frames[b]),
            );
        assert(s2[a] == s[a]);
    }
}

/// Appends a chunk of `poll_data` as a CRYPTO frame within `left` (split from `crypto_frame` for the rlimit).
#[verifier::spinoff_prover]
pub(super) fn push_crypto(
    off: u64,
    data: Vec<u8>,
    head: usize,
    left: &mut usize,
    fs: &mut Vec<Frame>,
    Ghost(k): Ghost<PacketKind>,
    Ghost(base): Ghost<int>,
    Ghost(room): Ghost<nat>,
)
    requires
        !(k is OneRtt),
        room <= MAX_DATAGRAM,
        tx_frames(frames_view(old(fs)@), k, base, *old(left) as nat, room),
        off + data@.len() <= VARINT_MAX,
        head == 1 + rfc_varint_min_len(off) + 2,
        old(fs)@.len() < crate::sent::MAX_REC_FRAMES,
        head < *old(left),
        data@.len() <= *old(left) - head,
    ensures
        frames_view(final(fs)@) == frames_view(old(fs)@).push(SpecFrame::Crypto { offset: off, data: data@ }),
        tx_frames(frames_view(final(fs)@), k, base, *final(left) as nat, room),
        extends(frames_view(old(fs)@), frames_view(final(fs)@)),
{
    let n = head - 2 + varint_len(data.len() as u64) + data.len();
    let ghost sf0 = frames_view(fs@);
    let ghost left0 = *left as nat;
    let ghost g = SpecFrame::Crypto { offset: off, data: data@ };
    proof {
        lemma_crypto_len(off, data@);
    }
    fs.push(Frame::Crypto { offset: off, data });
    *left = *left - n;
    proof {
        assert(frames_view(fs@) =~= sf0.push(g));
        lemma_tx_push(sf0, g, k, base, left0, room, *left as nat);
    }
}

/// Appends `f` if its encoding fits.
#[verifier::spinoff_prover]
pub(super) fn try_place(
    f: Frame,
    left: &mut usize,
    fs: &mut Vec<Frame>,
    Ghost(k): Ghost<PacketKind>,
    Ghost(base): Ghost<int>,
    Ghost(room): Ghost<nat>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (placed: bool)
    requires
        tx_frames(frames_view(old(fs)@), k, base, *old(left) as nat, room),
        frame_wf(f@),
        frame_permitted(spec_frame_type(f@), k),
        ack_eliciting(spec_frame_type(f@)),
        !(f@ is PathChallenge) && !(f@ is PathResponse),
        piece_of(f@) is None,
        k is OneRtt ==> !(f@ is Crypto),
    ensures
        final(bud).asked() <= old(bud).asked() + scratch(spec_frame_bytes(f@).len()) + frame_push(),
        final(bud).n() == old(bud).n(),
        tx_frames(frames_view(final(fs)@), k, base, *final(left) as nat, room),
        extends(frames_view(old(fs)@), frames_view(final(fs)@)),
        frame_pieces(frames_view(final(fs)@)) == frame_pieces(frames_view(old(fs)@)),
        !placed ==> final(fs)@ == old(fs)@ && *final(left) == *old(left),
        placed ==> final(fs)@.len() == old(fs)@.len() + 1 && final(fs)@.last()@ == f@,
        placed ==> *final(left) + spec_frame_bytes(f@).len() == *old(left),
        // QC6CUT5-R1: a frame within the cap and the room is placed.
        old(fs)@.len() < crate::sent::MAX_REC_FRAMES && spec_frame_bytes(f@).len() <= *old(left) ==> placed,
{
    // D19: the packet's frame cap (`tx_frames`).
    if fs.len() >= crate::sent::MAX_REC_FRAMES {
        return false;
    }
    let n = frame_len(&f, Tracked(bud));
    if n > *left {
        return false;
    }
    let ghost sf = frames_view(fs@);
    let ghost left0 = *left as nat;
    let ghost g = f@;
    proof { Budget::ask(bud, frame_push()); }
    fs.push(f);
    *left = *left - n;
    proof {
        assert(frames_view(fs@) =~= sf.push(g));
        lemma_tx_push(sf, g, k, base, left0, room, *left as nat);
        lemma_pieces_push_none(sf, g);
    }
    true
}

/// A datagram of the one packet `p`.
pub(super) proof fn lemma_one_packet(p: SpecOutPacket, k: PacketKind)
    ensures
        packets_len(seq![p]) == out_packet_len(p),
        packets_pns(seq![p], k) == if k == p.kind {
            seq![p.pn]
        } else {
            Seq::<u64>::empty()
        },
{
    let s = seq![p];
    assert(s.drop_last() =~= Seq::<SpecOutPacket>::empty());
    assert(s.last() == p);
    assert(packets_len(s.drop_last()) == 0);
    assert(packets_pns(s.drop_last(), k) == Seq::<u64>::empty());
    assert(Seq::<u64>::empty().push(p.pn) =~= seq![p.pn]);
}

/// Two steps, each the identity or `kept` on `id`, are `kept` on `id`.
pub(super) proof fn lemma_kept_steps(a: Paths, b: Paths, c: Paths, id: PathId)
    requires
        b == a || kept(a, b, id),
        c == b || kept(b, c, id),
    ensures
        kept(a, c, id),
{
}

/// An edit of path `id` that keeps its challenges keeps every path's.
pub(super) proof fn lemma_kept_chals(a: Paths, c: Paths, id: PathId)
    requires
        kept(a, c, id),
        c.path(id).chals == a.path(id).chals,
    ensures
        chals_same(a, c),
{
    assert forall|q: PathId| #[trigger] c.chals(q) == a.chals(q) by {
        assert(c.ever(q) == a.ever(q));
    }
}

/// PATH_RESPONSE frames echoing `r`, in order.
pub open spec fn resp_frames(r: Seq<[u8; 8]>) -> Seq<SpecFrame> {
    Seq::new(r.len(), |j: int| SpecFrame::PathResponse(r[j]@))
}

/// How many frames a path is owed.
pub(super) open spec fn n_path_frames(a: SpecPath) -> nat {
    a.responses.len() + if a.owed { 1nat } else { 0 }
}

/// The frames owed on a path, in the order they go: its responses, oldest first, then its owed challenge.
pub open spec fn path_frames_of(a: SpecPath) -> Seq<SpecFrame> {
    resp_frames(a.responses) + (if a.owed {
        seq![SpecFrame::PathChallenge(a.challenge.unwrap().0@)]
    } else {
        Seq::empty()
    })
}

/// `path_frames_of`, read frame by frame.
pub(super) proof fn lemma_path_frames_of(a: SpecPath)
    ensures
        path_frames_of(a).len() == n_path_frames(a),
        forall|j: int| 0 <= j < path_frames_of(a).len() ==> if j < a.responses.len() {
            #[trigger] path_frames_of(a)[j] == SpecFrame::PathResponse(a.responses[j]@)
        } else {
            a.owed && path_frames_of(a)[j] == SpecFrame::PathChallenge(a.challenge.unwrap().0@)
        },
{
}

/// PATH frames only, 9 bytes each.
pub(super) open spec fn path_frames_ok(sf: Seq<SpecFrame>) -> bool {
    &&& frames_sendable(sf, PacketKind::OneRtt)
    &&& spec_frames_bytes(sf).len() == 9 * sf.len()
    &&& forall|j: int| 0 <= j < sf.len() ==> #[trigger] sf[j] is PathResponse || sf[j] is PathChallenge
}

pub(super) proof fn lemma_path_frame_push(sf: Seq<SpecFrame>, f: SpecFrame)
    requires
        path_frames_ok(sf),
        f is PathChallenge || f is PathResponse,
        frame_wf(f),
    ensures
        path_frames_ok(sf.push(f)),
{
    lemma_frames_bytes_push(sf, f);
    lemma_path_frame_len(f);
    let s2 = sf.push(f);
    assert forall|j: int| 0 <= j < s2.len() implies frame_wf(#[trigger] s2[j]) && frame_permitted(
        spec_frame_type(s2[j]),
        PacketKind::OneRtt,
    ) && (s2[j] is PathResponse || s2[j] is PathChallenge) by {
        if j < sf.len() {
            assert(s2[j] == sf[j]);
        }
    }
}

/// A PATH_CHALLENGE or PATH_RESPONSE is 9 bytes.
pub(super) proof fn lemma_path_frame_len(f: SpecFrame)
    requires
        frame_wf(f),
        f is PathChallenge || f is PathResponse,
    ensures
        spec_frame_bytes(f).len() == 9,
{
    theorem_serialize_matches_rfc(spec_frame_type(f));
}

/// `spec_frame_bytes` of a CRYPTO frame.
pub(super) proof fn lemma_crypto_len(off: u64, d: Seq<u8>)
    requires
        off + d.len() <= VARINT_MAX,
    ensures
        spec_frame_bytes(SpecFrame::Crypto { offset: off, data: d }).len() == 1 + rfc_varint_min_len(off)
            + rfc_varint_min_len(d.len() as u64) + d.len(),
{
    theorem_serialize_matches_rfc(FRAME_CRYPTO);
    theorem_serialize_matches_rfc(off);
    theorem_serialize_matches_rfc(d.len() as u64);
}

} // verus!
