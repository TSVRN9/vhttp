//! What `wf` says of the ghost log.

use super::*;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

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
/// delay). A packet of nothing but an ACK needs an ack-eliciting packet received since the last ACK, and leaves none, so
/// `s` has one at most, and the next needs another such packet. That receiving one is what owes the ACK is `RecvPns::noted`,
/// in `gate_moves`.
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
        && !r1.ack_only_allowed_spec()
    &&& forall|i: int, j: int| 0 <= i < j < s.len() && (#[trigger] s[i]).kind == k && (#[trigger] s[j]).kind == k && only_acks(s[i])
        ==> !only_acks(s[j])
    // an ACK sent leaves nothing owed, whatever else is in its packet: no number waits for an ACK that has gone
    &&& forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == k && has_ack(s[i].frames) ==> r1.unreported() == Set::<u64>::empty()
}

/// Some frame is an ACK.
pub open spec fn has_ack(fs: Seq<SpecFrame>) -> bool {
    exists|j: int| 0 <= j < fs.len() && #[trigger] fs[j] is Ack
}

/// Packets none of which is a lone ACK of `k`, and a receive state left alone.
pub proof fn lemma_told_same(r: RecvPns, k: PacketKind, s: Seq<SpecOutPacket>)
    requires
        forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == k ==> !only_acks(s[i]) && !has_ack(s[i].frames),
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
    assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).kind == k && only_acks(t[i]) implies r0.ack_only_allowed_spec()
        && !r1.ack_only_allowed_spec() by {
        if i < s.len() {
            assert(t[i] == s[i]);
        } else {
            assert(one[0].kind == k && only_acks(one[0]));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() && (#[trigger] t[i]).kind == k && (#[trigger] t[j]).kind == k && only_acks(t[i])
        implies !only_acks(t[j]) by {
        assert(t[i] == s[i]);
        if j < s.len() {
            assert(t[j] == s[j]);
        } else {
            assert(one[0].kind == k && !rc.ack_only_allowed_spec());
        }
    }
}

/// One packet: an ACK first, and the state it leaves; or a state left alone and no lone ACK.
pub proof fn lemma_told_one(r0: RecvPns, r1: RecvPns, k: PacketKind, p: SpecOutPacket)
    requires
        r1 == r0 || (!r1.ack_only_allowed_spec() && r1.unreported() == Set::<u64>::empty() && ack_tells(p, k, r0)),
        p.kind == k && only_acks(p) ==> r0.ack_only_allowed_spec() && !r1.ack_only_allowed_spec(),
        p.kind == k && has_ack(p.frames) ==> r1.unreported() == Set::<u64>::empty(),
    ensures
        acks_told(r0, r1, k, seq![p]),
{
    reveal(acks_told);
    assert(seq![p][0] == p);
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
    assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).kind == k && only_acks(t[i]) implies r0.ack_only_allowed_spec()
        && !r1.ack_only_allowed_spec() by {
        assert(s[i].kind == k && only_acks(s[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() && (#[trigger] t[i]).kind == k && (#[trigger] t[j]).kind == k && only_acks(t[i])
        implies !only_acks(t[j]) by {
        assert(s[i].kind == k && only_acks(s[i]) && s[j].kind == k);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# A QUIC endpoint MUST NOT reuse a packet number within the same packet
//# number space in one connection.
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

/// The most updates `cid_updates` holds between polls. An `Add` goes out per CID we issue,
/// at most `ISSUE_CAP_LIFETIME` over the connection's life; one the peer retires stays routed (cid_route.rs). Add the original DCID's `Add` at accept and its `Remove` when the Initial keys go
/// (`cid_upd_room`). The queue is reserved at this capacity (`accept`), and `poll_cid_updates` empties it without
/// releasing the buffer.
pub const CID_UPDATES_CAP: usize = 2 + ISSUE_CAP_LIFETIME;

/// What bounds `cid_updates`' length: the original DCID's `Add` and, while no Handshake packet was processed, its pending `Remove`
/// (1, then 2 once it is pushed); an `Add` per sequence number issued.
pub open spec fn cid_upd_room(od_used: bool, l: LocalCids) -> int {
    (if od_used { 1int } else { 2int }) + l.next_seq_spec()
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
