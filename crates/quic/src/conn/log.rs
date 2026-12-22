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
