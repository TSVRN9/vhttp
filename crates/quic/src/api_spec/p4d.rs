//! CONN-IF-2, Phase 4d's interface (spec only): 1-RTT key update and AEAD limits (RFC 9001 §5.3, §5.5, §6.1 to §6.6).
//! The state is per connection, next to the connection's keys (quictls's `QuicServerG::keys`, whose 1-RTT slot it
//! replaces; ruling CONN-IF2-R1): the current pair and its Key Phase bit, the next pair (always held, §6.3), the
//! previous receive keys until 3 PTO after the update (§6.5), the lowest packet numbers sent and received in the
//! phase (§6.1, §6.5), the packets protected with the current keys and the failed authentications (§6.6). The exec
//! contract is `KeyPhaseApi` (api/p4d.rs).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead::{SpecKeyPair, SpecKeys};
use crate::codes::{AEAD_LIMIT_REACHED, KEY_UPDATE_ERROR};
use crate::datagram::SpecOutPacket;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality limit
//# is 2^23 encrypted packets; see Appendix B.1.
/// The confidentiality limit of AEAD_AES_128_GCM, the only suite offered (RFC 9001 §5.3).
pub open spec fn conf_limit() -> nat {
    0x80_0000
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the integrity limit is
//# 2^52 invalid packets; see Appendix B.1.
pub open spec fn integ_limit() -> nat {
    0x10_0000_0000_0000
}

/// Ruling CONN-IF2-R2: we initiate a key update once 2^23 - 2^20 packets are protected with the current keys (the
/// 2^20 left leave an acknowledgment of the phase time to arrive), and close with AEAD_LIMIT_REACHED at 2^23 - 2^10
/// if no update was possible by then (the 2^10 left carry the close; RFC 9001 §6.6's RECOMMENDED close "before
/// reaching a state where key updates are not possible").
pub open spec fn ku_at() -> nat {
    0x70_0000
}

pub open spec fn ku_close_at() -> nat {
    0x7F_FC00
}

/// The key-phase state's view.
pub struct SpecKeyPhase {
    /// The Key Phase bit of the current keys.
    pub phase: bool,
    pub cur: SpecKeyPair,
    /// The next phase's keys, always held (§6.3: "endpoints MUST be able to retain two sets of packet protection keys
    /// for receiving packets: the current and the next").
    pub next: SpecKeyPair,
    /// The previous phase's receive keys (§6.5), until `kp_prev_due`.
    pub prev_rx: Option<SpecKeys>,
    /// 3 PTO after the first packet received with the current keys (read only once there is one, `first_rx`).
    pub prev_until: u64,
    /// The lowest packet number sent with the current keys (§6.1).
    pub first_tx: Option<u64>,
    /// The lowest packet number received with the current keys (§6.5's selection).
    pub first_rx: Option<u64>,
    /// Packets protected with `cur.tx` (§6.6).
    pub sent: nat,
    /// Received packets that failed authentication, all keys and levels, the connection's lifetime (§6.6).
    pub failed: nat,
    /// The peer's update this phase began with, while no packet under the current keys has acknowledged a packet of the
    /// phase: its triggering packet number (§6.2).
    pub unacked_update: Option<u64>,
    /// The number of key updates before this phase, so `gen % 2` is the Key Phase bit (RFC 9001 §6).
    pub gen: nat,
    /// The highest number opened so far, 0 before any,
    pub top: u64,
    /// the highest opened with keys before the current ones,
    pub top_prev: u64,
    /// and the highest opened with keys before the previous ones.
    pub top_older: u64,
    /// Every packet opened and accepted, in the order they came: its number, and the phase whose receive keys opened it. (One
    /// refused with KEY_UPDATE_ERROR ends the connection and is not among them.)
    pub rx: Seq<(u64, nat)>,
    /// Every packet protected, in the order they went: its number, and the phase whose send keys protected it.
    pub tx: Seq<(u64, nat)>,
}

/// The header protection key never changes across phases (RFC 9001 §6: "The header protection keys are not
/// updated").
pub open spec fn hp_same(a: SpecKeyPair, b: SpecKeyPair) -> bool {
    a.rx.hp == b.rx.hp && a.tx.hp == b.tx.hp
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.5
//# Once an endpoint successfully receives a packet with a given packet
//# number, it MUST discard all packets in the same packet number space
//# with higher packet numbers if they cannot be successfully unprotected
//# with either the same key, or -- if there is a key update -- a
//# subsequent packet protection key; see Section 6.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
/// Of the packets opened, whatever order they came in, a higher number went with the same or newer keys: §5.5's discard, and
/// §6.4's case is refused (`kp_late`).
pub open spec fn rx_ordered(rx: Seq<(u64, nat)>) -> bool {
    forall|i: int, j: int| 0 <= i < rx.len() && 0 <= j < rx.len() && (#[trigger] rx[i]).0 < (#[trigger] rx[j]).0 ==> rx[i].1
        <= rx[j].1
}

/// `t` is the highest number of `rx` opened with the keys of a phase before `g`, 0 if none was.
#[verifier::opaque]
pub open spec fn top_of(rx: Seq<(u64, nat)>, t: u64, g: int) -> bool {
    &&& forall|i: int| 0 <= i < rx.len() && (#[trigger] rx[i]).1 < g ==> rx[i].0 <= t
    &&& t > 0 ==> exists|i: int| 0 <= i < rx.len() && (#[trigger] rx[i]).1 < g && rx[i].0 == t
}

/// The receive keys of phase `i` are held in phase `gen` (`prev`: the previous phase's are).
pub open spec fn rx_held(gen: nat, prev: bool, i: nat) -> bool {
    i == gen || i + 1 == gen && prev
}

/// Some packet of a phase after `i` was opened.
pub open spec fn rx_after(rx: Seq<(u64, nat)>, i: nat) -> bool {
    exists|j: int| 0 <= j < rx.len() && (#[trigger] rx[j]).1 > i
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
/// Some packet of phase `i` was opened.
pub open spec fn phase_opened(rx: Seq<(u64, nat)>, i: nat) -> bool {
    exists|j: int| 0 <= j < rx.len() && (#[trigger] rx[j]).1 == i
}

/// The packets opened (`rx`) and protected (`tx`) up to phase `gen`, its Key Phase bit `phase` and its lowest number received
/// `first_rx`; `prev`: the receive keys of the phase before are held; `t`: `top`, `top_prev` and `top_older`. Receive keys are gone only once a packet of a newer
/// phase was opened (§6.1), and a packet is protected with the keys of the newest phase so far (§6.4). The phases move on one at a
/// time, only from one a packet of which was opened, but from the first.
#[verifier::opaque]
pub open spec fn kp_history(phase: bool, gen: nat, prev: bool, first_rx: Option<u64>, t: (u64, u64, u64), rx: Seq<(u64, nat)>,
    tx: Seq<(u64, nat)>) -> bool {
    &&& phase == (gen % 2 == 1)
    &&& prev ==> gen >= 1
    &&& rx_ordered(rx)
    &&& top_of(rx, t.0, gen as int + 1)
    &&& top_of(rx, t.1, gen as int)
    &&& top_of(rx, t.2, gen - 1)
    &&& forall|i: int| 0 <= i < rx.len() ==> (#[trigger] rx[i]).1 <= gen && (rx[i].1 == gen ==> (first_rx matches Some(f) && f
        <= rx[i].0))
    &&& first_rx is Some ==> exists|i: int| 0 <= i < rx.len() && (#[trigger] rx[i]).1 == gen
    &&& forall|i: nat| i <= gen && !#[trigger] rx_held(gen, prev, i) ==> rx_after(rx, i)
    &&& forall|i: nat| 1 <= i < gen ==> #[trigger] phase_opened(rx, i)
    &&& forall|i: int| 0 <= i < tx.len() ==> (#[trigger] tx[i]).1 <= gen
    &&& forall|i: int, j: int| 0 <= i < j < tx.len() ==> (#[trigger] tx[i]).1 <= (#[trigger] tx[j]).1
}

/// The invariants every `KeyPhaseApi` state keeps.
pub open spec fn kp_inv(v: SpecKeyPhase) -> bool {
    &&& hp_same(v.cur, v.next)
    &&& v.prev_rx matches Some(k) ==> k.hp == v.cur.rx.hp
    &&& v.sent < conf_limit()
    // past the first phase, the keys before are held until a packet under the current ones was opened (RFC 9001 §6.1)
    &&& v.gen > 0 && v.first_rx is None ==> v.prev_rx is Some
    // the packet that began the phase is one of the phase
    &&& v.unacked_update matches Some(t) ==> (v.first_rx matches Some(f) && f <= t)
    &&& kp_history(v.phase, v.gen, v.prev_rx is Some, v.first_rx, (v.top, v.top_prev, v.top_older), v.rx, v.tx)
}

/// The state at the handshake's end: phase 0, nothing sent or received in it.
pub open spec fn kp_init(cur: SpecKeyPair, next: SpecKeyPair) -> SpecKeyPhase {
    SpecKeyPhase {
        phase: false,
        cur,
        next,
        prev_rx: None,
        prev_until: 0,
        first_tx: None,
        first_rx: None,
        sent: 0,
        failed: 0,
        unacked_update: None,
        gen: 0,
        top: 0,
        top_prev: 0,
        top_older: 0,
        rx: Seq::empty(),
        tx: Seq::empty(),
    }
}

/// Which receive keys a 1-RTT packet is tried with.
pub enum KeySel {
    Cur,
    Next,
    Prev,
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# For receiving packets during a key update, packets protected with
//# older keys might arrive if they were delayed by the network.
/// §6.5's selection (quinn's `PrevCrypto::end_packet` rule): the current keys for the current bit; for the other bit,
/// the previous keys while held and the packet is older than the phase's first received one (or none came yet), else
/// the next keys. Every packet is tried with exactly one key, so the bit's validity shows in no timing (§6.3's MUST
/// NOT, at this level; the CT half is 4d's row).
pub open spec fn key_sel(v: SpecKeyPhase, bit: bool, pn: u64) -> KeySel {
    if bit == v.phase {
        KeySel::Cur
    } else if v.prev_rx is Some && (v.first_rx matches Some(f) ==> pn < f) {
        KeySel::Prev
    } else {
        KeySel::Next
    }
}

/// The number of the receive keys that `sel` names while those in use have number `g`.
pub open spec fn gen_sel(g: nat, sel: KeySel) -> nat {
    match sel {
        KeySel::Cur => g,
        KeySel::Next => g + 1,
        KeySel::Prev => (g - 1) as nat,
    }
}

/// The receive keys `sel` names (the header protection key is the current one in every case).
pub open spec fn sel_keys(v: SpecKeyPhase, sel: KeySel) -> SpecKeys {
    let k = match sel {
        KeySel::Cur => v.cur.rx,
        KeySel::Next => v.next.rx,
        KeySel::Prev => v.prev_rx->0,
    };
    SpecKeys { key: k.key, iv: k.iv, hp: v.cur.rx.hp }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
/// §6.4's error, whichever of the two packets came first: packet `pn`, opened with the keys `sel` names, is numbered below one
/// opened with older keys. (The other order, a higher number with older keys, is never opened: `key_sel` tries the previous keys
/// only below every number of the current phase.)
pub open spec fn kp_late(v: SpecKeyPhase, sel: KeySel, pn: u64) -> bool {
    pn < match sel {
        KeySel::Cur => v.top_prev,
        KeySel::Next => v.top,
        KeySel::Prev => v.top_older,
    }
}

/// A packet opened that ends the connection with KEY_UPDATE_ERROR: §6.2's second update, or §6.4's order (`kp_late`).
pub open spec fn kp_refused(v: SpecKeyPhase, sel: KeySel, pn: u64) -> bool {
    sel is Next && v.unacked_update is Some || kp_late(v, sel, pn)
}

/// The higher of two packet numbers.
pub open spec fn pn_max(a: u64, b: u64) -> u64 {
    if a < b {
        b
    } else {
        a
    }
}

/// A 1-RTT packet's header with protection removed (Packet Number field at `o`).
pub open spec fn unmasked(pkt: Seq<u8>, o: nat, hp: Seq<u8>) -> Seq<u8> {
    crate::hp::rfc_hp_remove(pkt, o, crate::hp::rfc_hp_mask(hp, crate::hp::rfc_sample(pkt, o)))
}

/// Its Key Phase bit (RFC 9000 §17.3.1: 0x04 of the first byte, under header protection).
pub open spec fn kp_bit(pkt: Seq<u8>, o: nat, hp: Seq<u8>) -> bool {
    unmasked(pkt, o, hp)[0] & 4u8 != 0
}

/// Its packet number, decoded against `largest` (RFC 9000 §17.1, A.3), as `rfc_open` decodes it.
pub open spec fn kp_pn(pkt: Seq<u8>, o: nat, hp: Seq<u8>, largest: Option<u64>) -> u64 {
    let u = unmasked(pkt, o, hp);
    let n = crate::header::spec_pn_len(u[0]) as nat;
    crate::pn::rfc_decode_pn(largest, crate::pn::be_val(u.subrange(o as int, (o + n) as int)) as u64, 8 * n) as u64
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
//# If an endpoint detects a second update before it has
//# sent any packets with updated keys containing an acknowledgment for
//# the packet that initiated the key update, it indicates that its peer
//# has updated keys twice without awaiting confirmation.  An endpoint
//# MAY treat such consecutive key updates as a connection error of type
//# KEY_UPDATE_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.3
//# For this reason, endpoints MUST be able to retain two sets of packet
//# protection keys for receiving packets: the current and the next.
// scope: For this reason: the peer may update its keys at any time once the last update is acknowledged.
/// `rfc_unprotect_at`'s 1-RTT case under key update (4d replaces its `rfc_open(.., kp.rx, ..)` with this): the packet
/// opened with `key_sel`'s keys, with the selection; a packet that opens with the next keys while the peer's last
/// update is unacknowledged is the MAY above, taken (ruling CONN-IF2-R3, quinn's choice): `Err(KEY_UPDATE_ERROR)`, as is one
/// out of §6.4's order.
pub open spec fn rfc_open_1rtt(pkt: Seq<u8>, o: nat, v: SpecKeyPhase, largest: Option<u64>) -> Option<
    (u64, Result<Seq<SpecFrame>, u64>, KeySel),
> {
    let sel = key_sel(v, kp_bit(pkt, o, v.cur.rx.hp), kp_pn(pkt, o, v.cur.rx.hp, largest));
    match crate::protect::rfc_open(pkt, PacketKind::OneRtt, o, sel_keys(v, sel), largest) {
        None => None,
        Some((pn, r)) => Some(
            (
                pn,
                if kp_refused(v, sel, pn) {
                    Err(KEY_UPDATE_ERROR)
                } else {
                    r
                },
                sel,
            ),
        ),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
//# An endpoint
//# MAY treat such consecutive key updates as a connection error of type
//# KEY_UPDATE_ERROR.
/// `KEY_UPDATE_ERROR`'s acceptance clause (rule 5): only a second peer update before ours acknowledged the first.
pub open spec fn allowed_key_update_err(unacked: bool, next: bool) -> bool {
    &&& unacked  // rfc-quantity: unacked: RFC 9001 §6.2's update "before it has sent any packets with updated keys containing an acknowledgment for the packet that initiated the key update", SpecKeyPhase::unacked_update is Some
    &&& next  // rfc-quantity: next: RFC 9001 §6.2's "second update", the packet opened with the next keys (key_sel is Next)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
/// `KeyPhaseApi::open_1rtt`'s errors: the packet's own (`rfc_open`'s transcription of RFC 9000 §12.4, §17.3.1, passed
/// as `payload`), a consecutive key update, or a packet number out of the keys' order.
pub open spec fn allowed_open_1rtt_err(c: u64, payload: Option<u64>, unacked: bool, next: bool, late: bool) -> bool {
    ||| payload  // rfc-quantity: payload: the error rfc_open gives the packet (RFC 9000 §12.4 frame errors, §17.3.1 reserved bits), the RFC transcription the pipeline already returns
        == Some(c)  // rfc-quantity: c: the code returned, which must be the packet's own error (RFC 9000 §12.4, §17.3.1)
    ||| c == KEY_UPDATE_ERROR  // rfc-quantity: c: the code returned, RFC 9001 §6.2's KEY_UPDATE_ERROR (0x0e, §20.1 of RFC 9000)
        && allowed_key_update_err(unacked, next)
    ||| c == KEY_UPDATE_ERROR  // rfc-quantity: c: the code returned, RFC 9001 §6.4's KEY_UPDATE_ERROR (0x0e, §20.1 of RFC 9000)
        && late  // rfc-quantity: late: RFC 9001 §6.4's "newer keys were used for packets with lower packet numbers", the packet opened is numbered below one opened with older keys (kp_late, SpecKeyPhase::top_prev, top, top_older)
}

/// `now` plus three times the PTO.
pub open spec fn pto3_after(now: u64, pto: u64) -> u64 {
    crate::recovery::sat_add(now, crate::recovery::sat_add(pto, crate::recovery::sat_add(pto, pto)))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# An endpoint SHOULD retain old read keys for no more than three times
//# the PTO after having received a packet protected using the new keys.
/// The previous receive keys may go: a packet under the current keys was unprotected, 3 PTO ago.
pub open spec fn kp_prev_due(v: SpecKeyPhase, now: u64) -> bool {
    v.first_rx is Some && now >= v.prev_until
}

/// The state after a rotation to the next phase at `now`: the next keys become current, `nn` (the phase after,
/// derived by the caller with `next_secret`) next, the current receive keys previous until `kp_prev_due`.
pub open spec fn rotated(v: SpecKeyPhase, nn: SpecKeyPair, now: u64, pto: u64) -> SpecKeyPhase {
    SpecKeyPhase {
        phase: !v.phase,
        cur: v.next,
        next: nn,
        prev_rx: Some(v.cur.rx),
        prev_until: pto3_after(now, pto),
        first_tx: None,
        first_rx: None,
        sent: 0,
        failed: v.failed,
        unacked_update: None,
        gen: v.gen + 1,
        top: v.top,
        top_prev: v.top,
        top_older: v.top_prev,
        rx: v.rx,
        tx: v.tx,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
//# The endpoint MUST update its
//# send keys to the corresponding key phase in response, as described in
//# Section 6.1.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.5
//# Similarly, a packet that appears to trigger a key update but cannot be
//# unprotected successfully MUST be discarded.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.2
//# Sending keys MUST be updated before sending an acknowledgment for the
//# packet that was received with updated keys.
/// The receive step of one 1-RTT packet whose open gave `r` (`rfc_open_1rtt`): a failure counts (§6.6); a packet of the
/// current keys sets the phase's first received number; one of the next keys rotates (both directions, so the next
/// packet we send, and so the next ACK, is under the new keys: §6.2's "MUST be updated before sending an
/// acknowledgment") and records the update as unacknowledged; a previous-key packet only joins the history. Each raises the
/// highest number opened with its keys; a KEY_UPDATE_ERROR (`kp_refused`) changes nothing.
pub open spec fn kp_rx_step(
    old: SpecKeyPhase,
    new: SpecKeyPhase,
    r: Option<(u64, Result<Seq<SpecFrame>, u64>, KeySel)>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
) -> bool {
    match r {
        None => new == SpecKeyPhase { failed: old.failed + 1, ..old },
        Some((pn, res, sel)) => if kp_refused(old, sel, pn) {
            new == old
        } else {
            match sel {
            KeySel::Cur => new == SpecKeyPhase {
                top: pn_max(old.top, pn),
                first_rx: Some(
                    match old.first_rx {
                        Some(f) => if pn < f {
                            pn
                        } else {
                            f
                        },
                        None => pn,
                    },
                ),
                prev_until: if old.first_rx is None {
                    pto3_after(now, pto)
                } else {
                    old.prev_until
                },
                rx: old.rx.push((pn, old.gen)),
                ..old
            },
            KeySel::Prev => new == SpecKeyPhase {
                top: pn_max(old.top, pn),
                top_prev: pn_max(old.top_prev, pn),
                rx: old.rx.push((pn, (old.gen - 1) as nat)),
                ..old
            },
            KeySel::Next => new == SpecKeyPhase {
                first_rx: Some(pn),
                unacked_update: Some(pn),
                top: pn_max(old.top, pn),
                rx: old.rx.push((pn, old.gen + 1)),
                ..rotated(old, nn, now, pto)
            },
            }
        },
    }
}

/// The 1-RTT header with the Key Phase bit `kp` (`spec_header_bytes` writes 0 until 4d).
pub open spec fn header_kp(p: SpecOutPacket, kp: bool) -> Seq<u8> {
    crate::header::spec_short_header_bytes(p.dcid, kp, p.spin, p.pn, p.pn_len)
}

/// `rfc_protect` for a 1-RTT packet under key phase `kp` (AEAD, then header protection; RFC 9001 §5.3, §5.4.1, §6).
pub open spec fn rfc_protect_kp(p: SpecOutPacket, k: SpecKeys, kp: bool) -> Seq<u8> {
    let h = header_kp(p, kp);
    let o = (h.len() - p.pn_len) as nat;
    let w = h + crypto::gcm::spec_gcm_seal(
        k.key,
        crate::aead::rfc_nonce(k.iv, p.pn),
        h,
        crate::protect::spec_plaintext(p),
    );
    crate::hp::rfc_hp_apply(w, o, crate::hp::rfc_hp_mask(k.hp, crate::hp::rfc_sample(w, o)))
}

/// A packet's frames acknowledge packet number `t` (RFC 9001 §6.2: "containing an acknowledgment for the packet that
/// initiated the key update").
pub open spec fn acks_through(fs: Seq<SpecFrame>, t: u64) -> bool {
    exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::Ack(a) && crate::ack::ack_contains(a, t))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a subsequent key update
//# unless it has received an acknowledgment for a packet that was sent
//# protected with keys from the current key phase.
/// A packet's frames acknowledge a packet numbered `f` or above. With `f` the lowest number received under the current
/// keys that is a packet of the phase (§6.4: no higher number is under older keys), so from here on the peer may update
/// again. The packet that began the phase need not be the one: it may never be acknowledged (the connection drops it, or
/// its range is not sent), and the peer may not wait for it.
pub open spec fn acks_from(fs: Seq<SpecFrame>, f: u64) -> bool {
    exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::Ack(a) && f <= a.largest)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST count the number of encrypted packets for each set of
//# keys.
/// For the 1-RTT keys only: the Initial and Handshake keys' count is their packet number, which ends at 2^23 (`pn_end`).
/// The send step of one 1-RTT packet `p` under the current keys: counted, the phase's first sent number set, and the
/// peer's update acknowledged once `p` acknowledges a packet of the phase (`acks_from`).
pub open spec fn kp_tx_step(old: SpecKeyPhase, new: SpecKeyPhase, p: SpecOutPacket) -> bool {
    new == SpecKeyPhase {
        sent: old.sent + 1,
        first_tx: Some(
            match old.first_tx {
                Some(f) => f,
                None => p.pn,
            },
        ),
        unacked_update: match old.unacked_update {
            Some(t) => if old.first_rx matches Some(f) && acks_from(p.frames, f) {
                None
            } else {
                Some(t)
            },
            None => None,
        },
        tx: old.tx.push((p.pn, old.gen)),
        ..old
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a key update prior to having confirmed
//# the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# It is RECOMMENDED that endpoints immediately close the
//# connection with a connection error of type AEAD_LIMIT_REACHED before
//# reaching a state where key updates are not possible.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST initiate a key update
//# before sending more protected packets than the confidentiality limit
//# for the selected AEAD permits.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# Endpoints SHOULD wait three times
//# the PTO before initiating a key update after receiving an
//# acknowledgment that confirms that the previous key update was
//# received.
/// §6.1's permission: the handshake confirmed (a server's at completion, RFC 9001 §4.1.2) and an acknowledgment, the
/// 1-RTT space's largest acknowledged `acked`, of a packet sent in this phase; and the previous keys gone or due, so a
/// rotation never drops keys a delayed packet still needs (§6.5).
/// With a packet of this phase acknowledged but none received, an update would drop old keys that MUST be retained, so
/// it is not possible, and near the confidentiality limit AEAD_LIMIT_REACHED is allowed (`allowed_aead_limit_err`'s
/// `!may`). A peer following §6.2 does not produce that state: it updates its send keys before it acknowledges, so
/// its acknowledgment comes in a packet of this phase.
/// Once a packet of this phase was received, the 3 PTO are only §6.5's SHOULD: at `ku_close_at` §6.6's MUST wins and the
/// update goes ahead without them. Delayed packets under the old keys may then be lost (`lemma_may_initiate_rejects`).
pub open spec fn may_initiate(v: SpecKeyPhase, confirmed: bool, acked: Option<u64>, now: u64) -> bool {
    &&& confirmed
    &&& v.first_tx matches Some(f) && acked matches Some(a) && a >= f
    &&& v.prev_rx is None || kp_prev_due(v, now) || v.first_rx is Some && v.sent >= ku_close_at()
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# Endpoints MUST initiate a key update
//# before sending more protected packets than the confidentiality limit
//# for the selected AEAD permits.
/// Our own update is due (ruling CONN-IF2-R2: a server initiates only for the limit).
pub open spec fn ku_due(v: SpecKeyPhase) -> bool {
    v.sent >= ku_at()
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of received packets that fail
//# authentication within the connection, across all keys, exceeds the
//# integrity limit for the selected AEAD, the endpoint MUST immediately
//# close the connection with a connection error of type
//# AEAD_LIMIT_REACHED and not process any more packets.
/// AEAD_LIMIT_REACHED is due: the integrity limit exceeded, or the confidentiality limit near with no update
/// possible.
pub open spec fn aead_close_due(v: SpecKeyPhase, may: bool) -> bool {
    ||| v.failed > integ_limit()
    ||| v.sent >= ku_close_at() && !may
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If a key update is not possible or
//# integrity limits are reached, the endpoint MUST stop using the
//# connection and only send stateless resets in response to receiving
//# packets.  It is RECOMMENDED that endpoints immediately close the
//# connection with a connection error of type AEAD_LIMIT_REACHED before
//# reaching a state where key updates are not possible.
/// AEAD_LIMIT_REACHED's acceptance clause (rule 5), the close's trigger as the RFC states it.
pub open spec fn allowed_aead_limit_err(failed: nat, sent: nat, may: bool) -> bool {
    ||| failed > integ_limit()  // rfc-quantity: failed: RFC 9001 §6.6's "received packets that fail authentication within the connection, across all keys", SpecKeyPhase::failed
    ||| sent >= ku_close_at()  // rfc-quantity: sent: RFC 9001 §6.6's "number of encrypted packets for each set of keys" for the current keys, SpecKeyPhase::sent
        && !may  // rfc-quantity: may: RFC 9001 §6.1's permission to initiate a key update (may_initiate), "a key update is not possible" when false
}

/// The old receive keys are dropped at their deadline (§6.1, §6.5; `kp_prev_due`).
pub open spec fn kp_timeout_step(old: SpecKeyPhase, new: SpecKeyPhase, now: u64) -> bool {
    if old.prev_rx is Some && kp_prev_due(old, now) {
        new == SpecKeyPhase { prev_rx: None, ..old }
    } else {
        new == old
    }
}

/// The key state's next deadline (none while no packet under the current keys came: the old keys stay).
pub open spec fn kp_deadline(v: SpecKeyPhase) -> Option<u64> {
    if v.prev_rx is Some && v.first_rx is Some {
        Some(v.prev_until)
    } else {
        None
    }
}

/// Non-vacuity witnesses (rule 5): neither error is allowed of a fresh state.
pub proof fn lemma_allowed_key_update_err_rejects()
    ensures
        !allowed_key_update_err(false, true),
        !allowed_key_update_err(true, false),
        allowed_key_update_err(true, true),
{
}

pub proof fn lemma_allowed_open_1rtt_err_rejects()
    ensures
        !allowed_open_1rtt_err(KEY_UPDATE_ERROR, None, false, true, false),
        !allowed_open_1rtt_err(0x0a, Some(0x07), true, true, true),
        allowed_open_1rtt_err(0x0a, Some(0x0a), false, false, false),
        allowed_open_1rtt_err(KEY_UPDATE_ERROR, None, false, false, true),
{
}

pub proof fn lemma_allowed_aead_limit_err_rejects()
    ensures
        !allowed_aead_limit_err(0, 0, false),
        !allowed_aead_limit_err(0, ku_close_at() as nat, true),
        allowed_aead_limit_err(integ_limit() + 1, 0, true),
{
}

/// `may_initiate` with the retention counted from the update alone (`until`, `rotated`'s 3 PTO), whether or not a packet
/// under the current keys was opened: what §6.1's MUST rules out.
pub open spec fn may_initiate_by_clock(v: SpecKeyPhase, confirmed: bool, acked: Option<u64>, now: u64, until: u64) -> bool {
    &&& confirmed
    &&& v.first_tx matches Some(f) && acked matches Some(a) && a >= f
    &&& v.prev_rx is None || now >= until
}

/// Rule 5 for `may_initiate`. `w`: confirmed, a packet of the phase acknowledged, none received, at `ku_close_at`: the
/// state its retention adds to AEAD_LIMIT_REACHED's acceptance, and the only one, against the clock alone. At
/// `ku_close_at` an update is not possible only unconfirmed, with nothing of this phase acknowledged, or in `w`'s state.
/// `x`: `w` once a packet of the phase came, its 3 PTO still running: the update goes ahead. Any update, that one too,
/// leaves the current receive keys as the previous ones, not due and with no deadline until a packet of the new phase
/// comes, so the timer step leaves them (`kp_timeout_step`).
pub proof fn lemma_may_initiate_rejects(cur: SpecKeyPair, next: SpecKeyPair, nn: SpecKeyPair)
    requires
        hp_same(cur, next),
        hp_same(next, nn),
    ensures
        ({
            let w = SpecKeyPhase { first_tx: Some(7), sent: ku_close_at(), ..rotated(kp_init(cur, next), nn, 0, 1) };
            let x = SpecKeyPhase { first_rx: Some(5), prev_until: 9, top: 5, rx: seq![(5, 1)], ..w };
            &&& kp_inv(w)
            &&& !may_initiate(w, true, Some(7), 3)
            &&& may_initiate_by_clock(w, true, Some(7), 3, 3)
            &&& allowed_aead_limit_err(0, w.sent, may_initiate(w, true, Some(7), 3))
            &&& !allowed_aead_limit_err(0, w.sent, may_initiate_by_clock(w, true, Some(7), 3, 3))
            &&& kp_inv(x) && ku_due(x) && !kp_prev_due(x, 3)
            &&& may_initiate(x, true, Some(7), 3)
            &&& !may_initiate(SpecKeyPhase { sent: ku_at(), ..x }, true, Some(7), 3)
            &&& !aead_close_due(x, may_initiate(x, true, Some(7), 3))
        }),
        forall|v: SpecKeyPhase, confirmed: bool, acked: Option<u64>, now: u64|
            v.sent >= ku_close_at() && !#[trigger] may_initiate(v, confirmed, acked, now) ==> {
                ||| !confirmed
                ||| !(v.first_tx matches Some(f) && acked matches Some(a) && a >= f)
                ||| v.prev_rx is Some && v.first_rx is None
            },
        forall|v: SpecKeyPhase, confirmed: bool, acked: Option<u64>, now: u64, until: u64|
            allowed_aead_limit_err(v.failed, v.sent, #[trigger] may_initiate(v, confirmed, acked, now))
                && !allowed_aead_limit_err(v.failed, v.sent, #[trigger] may_initiate_by_clock(v, confirmed, acked, now, until))
                ==> v.sent >= ku_close_at() && v.prev_rx is Some && v.first_rx is None,
        forall|v: SpecKeyPhase, n: SpecKeyPair, now: u64, pto: u64, t: u64|
            #![trigger kp_prev_due(rotated(v, n, now, pto), t)]
            {
                let r = rotated(v, n, now, pto);
                &&& r.prev_rx == Some(v.cur.rx)
                &&& !kp_prev_due(r, t)
                &&& kp_deadline(r) is None
                &&& kp_timeout_step(r, r, t)
            },
{
    reveal(kp_history);
    reveal(top_of);
    assert(seq![(5u64, 1nat)][0] == (5u64, 1nat));
    let x = seq![(5u64, 1nat)];
    assert(x[0].1 == 1);
}

/// `key_sel` reaches every key: the current bit, an old packet with previous keys held, a new packet otherwise.
pub proof fn lemma_key_sel_rejects(v: SpecKeyPhase, k: SpecKeys)
    requires
        v.prev_rx == Some(k),
        v.first_rx == Some(10u64),
    ensures
        key_sel(v, v.phase, 3) is Cur,
        key_sel(v, !v.phase, 3) is Prev,
        key_sel(v, !v.phase, 11) is Next,
{
}

} // verus!
