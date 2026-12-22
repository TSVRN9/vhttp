//! What `wf` says of the ghost log.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::{end_on, lemma_high_cat, lemma_high_le, rfc_high};

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed};

/// The `Sent` sizes of an amplification trace, in order.
pub open spec fn sent_entries(t: Seq<AmpEv>) -> Seq<nat>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            AmpEv::Sent(n) => sent_entries(t.drop_last()).push(n),
            _ => sent_entries(t.drop_last()),
        }
    }
}

/// The lengths of the datagrams logged on path `q`, in order.
pub open spec fn log_sends(log: Seq<SpecOutDatagram>, q: PathId) -> Seq<nat>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else if log.last().path == q {
        log_sends(log.drop_last(), q).push(out_datagram_len(log.last()))
    } else {
        log_sends(log.drop_last(), q)
    }
}

/// The packet numbers of the packets of kind `k`, in order.
pub open spec fn packets_pns(s: Seq<SpecOutPacket>, k: PacketKind) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.last().kind == k {
        packets_pns(s.drop_last(), k).push(s.last().pn)
    } else {
        packets_pns(s.drop_last(), k)
    }
}

/// The packet numbers of space `k` across the log, in order.
pub open spec fn log_pns(log: Seq<SpecOutDatagram>, k: PacketKind) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        log_pns(log.drop_last(), k) + packets_pns(log.last().packets, k)
    }
}

/// Nothing in the packet but an ACK and padding.
pub open spec fn only_acks(p: SpecOutPacket) -> bool {
    forall|j: int| 0 <= j < p.frames.len() ==> #[trigger] p.frames[j] is Ack || p.frames[j] is Padding
}

/// `p`, of space `k`, opens with an ACK of every packet number `r` had not reported.
pub open spec fn ack_tells(p: SpecOutPacket, k: PacketKind, r: RecvPns) -> bool {
    &&& p.kind == k
    &&& p.frames.len() > 0
    &&& p.frames[0] matches SpecFrame::Ack(a) && forall|u: u64| #[trigger] r.unreported().contains(u) ==> ack_contains(a, u)
}

/// What sending the packets `s` does to space `k`'s receive state, `r0` before and `r1` after: nothing, or they carry
/// an ACK of all it had not reported. So no owed ACK is forgotten without being sent (then `acks_later` bounds its
/// delay). A packet of nothing but an ACK needs an ack-eliciting packet received since the last ACK, and leaves none.
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Since packets containing only ACK frames are not congestion
//# controlled, an endpoint MUST NOT send more than one such packet in
//# response to receiving an ack-eliciting packet.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# An endpoint MUST NOT send a non-ack-eliciting packet in response to a
//# non-ack-eliciting packet, even if there are packet gaps that precede
//# the received packet.
#[verifier::opaque]
pub open spec fn acks_told(r0: RecvPns, r1: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>) -> bool {
    &&& r1 == r0 || {
        &&& !r1.ack_only_allowed_spec()
        &&& r1.unreported() == Set::<u64>::empty()
        &&& exists|i: int| 0 <= i < s.len() && ack_tells(#[trigger] s[i], k, r0)
    }
    &&& forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == k && only_acks(s[i]) ==> r0.ack_only_allowed_spec()
}

/// Packets none of which is a lone ACK of `k`, and a receive state left alone.
pub proof fn lemma_told_same(r: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>)
    requires
        forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == k ==> !only_acks(s[i]),
    ensures
        acks_told(r, r, k, s),
{
    reveal(acks_told);
}

/// `p` joins `s`: at most one lone ACK, since one leaves none allowed.
pub proof fn lemma_told_push(r0: RecvPns, rc: RecvPns, r1: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>, p: SpecOutPacket)
    requires
        acks_told(r0, rc, k, s),
        acks_told(rc, r1, k, seq![p]),
    ensures
        acks_told(r0, r1, k, s.push(p)),
{
    reveal(acks_told);
    let t = s.push(p);
    let one = seq![p];
    assert(one[0] == p);
    assert(t[s.len() as int] == p);
    if rc != r0 {
        let i = choose|i: int| 0 <= i < s.len() && ack_tells(#[trigger] s[i], k, r0);
        assert(ack_tells(t[i], k, r0));
    } else if r1 != r0 {
        assert(ack_tells(t[s.len() as int], k, r0));
    }
    assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).kind == k && only_acks(t[i]) implies r0.ack_only_allowed_spec() by {
        if i < s.len() {
            assert(t[i] == s[i]);
        } else {
            assert(one[0].kind == k && only_acks(one[0]));
        }
    }
}

/// Only the packets' kinds and frames are read: padding changes neither.
pub proof fn lemma_told_padded(r0: RecvPns, r1: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>, t: Seq<SpecOutPacket>)
    requires
        acks_told(r0, r1, k, s),
        t.len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] t[i]).kind == s[i].kind && t[i].frames == s[i].frames,
    ensures
        acks_told(r0, r1, k, t),
{
    reveal(acks_told);
    if r1 != r0 {
        let i = choose|i: int| 0 <= i < s.len() && ack_tells(#[trigger] s[i], k, r0);
        assert(ack_tells(t[i], k, r0));
    }
    assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).kind == k && only_acks(t[i]) implies r0.ack_only_allowed_spec() by {
        assert(s[i].kind == k && only_acks(s[i]));
    }
}

/// No frame of `fs` carries stream data or a final size.
pub open spec fn no_stream_data(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !(#[trigger] fs[j] is Stream) && !(fs[j] is ResetStream)
}

/// Every STREAM frame of `fs` ends within its stream's bytes sent, which are within the peer's limits in `st` (`tx_ok`;
/// their sum within MAX_DATA is `Streams::wf`), and a RESET_STREAM's final size is its stream's bytes sent. No streams, no
/// stream data.
#[verifier::opaque]
pub open spec fn frames_within(st: Option<Streams>, fs: Seq<SpecFrame>) -> bool {
    match st {
        Some(x) => forall|j: int| 0 <= j < fs.len() ==> tx_ok(x, #[trigger] fs[j]),
        None => no_stream_data(fs),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
//# Senders MUST NOT send data in excess of either limit.
/// The packets `s` stay within the peer's flow control limits as the streams `st` hold them after the send.
#[verifier::opaque]
pub open spec fn within_limits(st: Option<Streams>, s: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> frames_within(st, (#[trigger] s[i]).frames)
}

pub proof fn lemma_no_data_within(st: Option<Streams>, fs: Seq<SpecFrame>)
    requires
        no_stream_data(fs),
    ensures
        frames_within(st, fs),
{
    reveal(frames_within);
}

/// A long-header packet carries no stream data, so any streams' limits hold for it.
pub proof fn lemma_long_within(st: Option<Streams>, s: Seq<SpecOutPacket>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).kind is OneRtt) && frames_sendable(s[i].frames, s[i].kind),
    ensures
        within_limits(st, s),
{
    reveal(within_limits);
    assert forall|i: int| 0 <= i < s.len() implies frames_within(st, (#[trigger] s[i]).frames) by {
        let fs = s[i].frames;
        assert forall|j: int| 0 <= j < fs.len() implies !(#[trigger] fs[j] is Stream) && !(fs[j] is ResetStream) by {
            assert(frame_permitted(spec_frame_type(fs[j]), s[i].kind));
            if let SpecFrame::Stream { offset, fin, .. } = fs[j] {
                lemma_stream_type_bits(if offset > 0 { 4 } else { 0 }, if fin { 1 } else { 0 });
            }
        }
        lemma_no_data_within(st, fs);
    }
}

pub proof fn lemma_within_push(st: Option<Streams>, s: Seq<SpecOutPacket>, p: SpecOutPacket)
    requires
        within_limits(st, s),
        frames_within(st, p.frames),
    ensures
        within_limits(st, s.push(p)),
{
    reveal(within_limits);
    let t = s.push(p);
    assert forall|i: int| 0 <= i < t.len() implies frames_within(st, (#[trigger] t[i]).frames) by {
        if i < s.len() {
            assert(t[i] == s[i]);
        }
    }
}

/// The frames of the packets `s`, in order.
pub open spec fn pkts_frames(s: Seq<SpecOutPacket>) -> Seq<SpecFrame>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        pkts_frames(s.drop_last()) + s.last().frames
    }
}

/// Every frame sent, in order.
pub open spec fn log_frames(log: Seq<SpecOutDatagram>) -> Seq<SpecFrame>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        log_frames(log.drop_last()) + pkts_frames(log.last().packets)
    }
}

/// The bytes sent on stream `id`, as `st` counts them.
pub open spec fn sent_on(st: Option<Streams>, id: u64) -> nat {
    match st {
        Some(s) if s.ends_spec().contains_key(id) => s.ends_spec()[id],
        _ => 0,
    }
}

/// `within_limits`' packets end within what `st` counts sent.
pub proof fn lemma_within_high(st: Option<Streams>, s: Seq<SpecOutPacket>, id: u64)
    requires
        within_limits(st, s),
        st matches Some(x) ==> x.wf(),
    ensures
        rfc_high(pkts_frames(s), id) <= sent_on(st, id),
    decreases s.len(),
{
    if s.len() > 0 {
        reveal(within_limits);
        reveal(frames_within);
        let q = s.drop_last();
        let fs = s.last().frames;
        assert forall|i: int| 0 <= i < q.len() implies frames_within(st, (#[trigger] q[i]).frames) by {
            assert(q[i] == s[i]);
        }
        lemma_within_high(st, q, id);
        assert(frames_within(st, s[s.len() - 1].frames));
        if let Some(x) = st {
            x.lemma_send_limits();
            assert forall|i: int| 0 <= i < fs.len() implies end_on(#[trigger] fs[i], id) <= sent_on(st, id) by {
                assert(tx_ok(x, fs[i]));
                assert(x.tx_part(id) is Some ==> x.ends_spec().contains_key(id));
            }
        }
        lemma_high_le(fs, id, sent_on(st, id));
        lemma_high_cat(pkts_frames(q), fs, id);
    }
}

/// Padding changes no frame.
pub proof fn lemma_within_same(a: Option<Streams>, b: Option<Streams>, s: Seq<SpecOutPacket>, t: Seq<SpecOutPacket>)
    requires
        within_limits(a, s),
        b == a,
        t.len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] t[i]).frames == s[i].frames,
    ensures
        within_limits(b, t),
{
    reveal(within_limits);
    reveal(frames_within);
    assert forall|i: int| 0 <= i < t.len() implies frames_within(b, (#[trigger] t[i]).frames) by {
        assert(frames_within(a, s[i].frames));
    }
}

/// Strictly increasing, and below `next` (the space's next packet number).
pub open spec fn pns_ok(s: Seq<u64>, next: u64) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < next
}

/// The end of space `k`'s packet numbers. A space numbers its packets from 0 without a gap, and each of Initial and
/// Handshake has one key for its whole life, so its next number is the count of packets sealed under that key: it ends at
/// AEAD_AES_128_GCM's confidentiality limit. 1-RTT ends at 2^62 - 1 (RFC 9000 §12.3); its keys are counted by the key phase.
pub open spec fn pn_end(k: PacketKind) -> u64 {
    match k {
        PacketKind::OneRtt => PN_MAX,
        _ => AEAD_CONF_LIMIT,
    }
}

/// `pn_end`, executable.
pub fn pn_end_of(k: PacketKind) -> (r: u64)
    ensures
        r == pn_end(k),
{
    match k {
        PacketKind::OneRtt => PN_MAX,
        _ => AEAD_CONF_LIMIT,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# An endpoint MUST initiate a key update (Section 6) prior to exceeding
//# any limit set for the AEAD that is in use.
/// Over every datagram ever sent, at most the confidentiality limit of packets under the Initial key, and under the Handshake
/// key. Neither can be updated, so the connection ends first (`poll_transmit`).
pub open spec fn hs_sealed_ok(log: Seq<SpecOutDatagram>) -> bool {
    &&& log_pns(log, PacketKind::Initial).len() <= crate::api_spec::p4d::conf_limit()
    &&& log_pns(log, PacketKind::Handshake).len() <= crate::api_spec::p4d::conf_limit()
}

/// Strictly increasing numbers below `next` are at most `next` many.
pub proof fn lemma_pns_len(s: Seq<u64>, next: u64)
    requires
        pns_ok(s, next),
    ensures
        s.len() <= next,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert(forall|i: int| 0 <= i < t.len() ==> t[i] == s[i]);
        lemma_pns_len(t, s.last());
    }
}

/// Some active peer CID we have used is `c`. An unused one is held by no path, so `use_next()`
/// gives a new destination its own CID, and every CID we send with has its token in
/// `used_tokens()`.
pub open spec fn used_cid(e: Seq<PeerEntry>, c: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c && e[i].3
}

/// `cid_updates` carries our CIDs only; `poll_cid_updates` adds the token updates.
pub open spec fn cids_only(s: Seq<CidUpdate>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] is Add || s[i] is Remove
}

/// The most updates `cid_updates` holds between polls. An `Add` goes out per CID we issue
/// and a `Remove` per CID the peer retires (RFC 9000 §5.1.1, §19.16), at most `ISSUE_CAP_LIFETIME` each over the
/// connection's life. Add the original DCID's `Add` at accept and its `Remove` when the Initial keys go
/// (`cid_upd_room`). The queue is reserved at this capacity (`accept`), and `poll_cid_updates` empties it without
/// releasing the buffer.
pub const CID_UPDATES_CAP: usize = 2 + 2 * ISSUE_CAP_LIFETIME;

/// What bounds `cid_updates`' length: the original DCID's `Add` and, while Initial keys live, its pending `Remove`
/// (1, then 2 once it is pushed); an `Add` per sequence number issued; a `Remove` per one retired (issued, not active).
pub open spec fn cid_upd_room(live_i: bool, l: LocalCids) -> int {
    (if live_i { 1int } else { 2int }) + 2 * l.next_seq_spec() - l.active_spec().len()
}

/// Each queued CID is at most `MAX_CID_LEN` bytes (the original DCID; ours are 8), so a payload fits its allocation.
pub open spec fn cid_payloads_ok(s: Seq<CidUpdate>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() && #[trigger] s[i] is Add ==> s[i]->Add_0@.len() <= MAX_CID_LEN
    &&& forall|i: int| 0 <= i < s.len() && #[trigger] s[i] is Remove ==> s[i]->Remove_0@.len() <= MAX_CID_LEN
}

/// No `AddToken` precedes a `RemoveToken`: otherwise a connection briefly holds more than
/// `PEER_CID_CAP` tokens, and with every connection at the cap `AddToken` fails at `MAX_TOKENS`.
pub open spec fn removes_before_adds(s: Seq<CidUpdate>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() && #[trigger] s[i] is AddToken ==> !(#[trigger] s[j] is RemoveToken)
}

/// Each token update in `s` is a real change from `before` to `after`.
pub open spec fn tokens_changed(s: Seq<CidUpdate>, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> match #[trigger] s[i] {
            CidUpdate::RemoveToken(t) => before.contains(t) && !after.contains(t),
            CidUpdate::AddToken(t) => after.contains(t) && !before.contains(t),
            _ => true,
        }
}

/// `s` holds a token update for every change from `before` to `after`.
pub open spec fn tokens_covered(s: Seq<CidUpdate>, before: Seq<[u8; 16]>, after: Seq<[u8; 16]>) -> bool {
    &&& forall|i: int|
        0 <= i < before.len() && !after.contains(before[i]) ==> s.contains(
            CidUpdate::RemoveToken(#[trigger] before[i]),
        )
    &&& forall|i: int|
        0 <= i < after.len() && !before.contains(after[i]) ==> s.contains(
            CidUpdate::AddToken(#[trigger] after[i]),
        )
}

/// The reason phrase a close keeps: its first 64 bytes (`Lifecycle::enter_closing`'s cap).
pub open spec fn reason_cap(r: Seq<u8>) -> Seq<u8> {
    r.take(if r.len() > 64 { 64int } else { r.len() as int })
}

} // verus!
