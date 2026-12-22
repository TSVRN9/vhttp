//! CONN-IF-2, Phase 10a's interface (spec only): admission and bounds.
//! - a handshake deadline set once at accept (`hs_deadline`), never refreshed; at it an incomplete handshake
//!   ends silently (`hs_timeout_step`, ruling CONN-IF2-R6), and `next_timeout` covers it (`hs_covered`, one more term
//!   in `open_timeout`).
//! - bind-maxconns, bind-retry, cat-C10: a client Initial that matches no connection is admitted, answered with a
//!   Retry (RFC 9000 §8.1.2) or refused, by `admission_spec`; the Retry packet and token are `rfc_retry_packet` and
//!   `retry_token` (ruling CONN-IF2-R7).
//! - aud-s6, sc-cf-path-evict: the victim a full path table may evict (`evict_ok`).
//! - RFC 9000 §9.3.2: `fall_back`'s target is the most recent usable validated path (`fallback_target`).
//! - aud-s4, sc-cf-poll-termination: the decreasing measure is `PollMeasureApi`'s (api/p10a.rs).
//!
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[allow(unused_imports)]
use super::conn_vocab::*;
use crate::datagram::PathId;
use crate::lifecycle::Phase;
use crate::path::{Paths, PathState};
use crate::payload::PacketKind;

verus! {

/// The handshake deadline (docs/rca/2026-12-22-handshake-no-deadline.md, ruling CONN-IF2-R6): 10 s from accept,
/// quic-go's (2 x its 5 s HandshakeIdleTimeout); ngtcp2's `handshake_timeout` is the same knob. Far above any honest
/// handshake (RFC 9002's kInitialRtt is 333 ms), and it bounds a slot held by a client that never finishes (the idle
/// timeout alone does not: every Initial restarts it).
pub open spec fn hs_timeout_us() -> u64 {
    10_000_000
}

/// The handshake deadline of a connection accepted at `now`.
pub open spec fn hs_deadline(now: u64) -> u64 {
    if now as int + hs_timeout_us() as int <= u64::MAX as int {
        (now + hs_timeout_us()) as u64
    } else {
        u64::MAX
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# If a max_idle_timeout is specified by either endpoint in its
//# transport parameters (Section 18.2), the connection is silently
//# closed and its state is discarded when it remains idle for longer
//# than the minimum of the max_idle_timeout value advertised by both
//# endpoints.
/// `conn_step_on_timeout`'s new clause: an Open connection whose handshake is not complete at `now >= dl`
/// (its `hs_deadline`) is Closed, silently, as the idle timeout closes (nothing sent, so nothing a spoofed Initial can
/// draw out; ngtcp2's NGTCP2_ERR_HANDSHAKE_TIMEOUT does the same).
pub open spec fn hs_timeout_step(old: SpecConn, new: SpecConn, now: u64, dl: u64) -> bool {
    old.v_phase_spec() is Open && !old.v_live(PacketKind::OneRtt) && now >= dl ==> {
        &&& new.v_phase_spec() is Closed
        &&& new.out_log == old.out_log
    }
}

/// `next_timeout_ok`'s new clause: while the handshake is incomplete, `r` is no later than its deadline.
pub open spec fn hs_covered(v: SpecConn, r: Option<u64>, dl: u64) -> bool {
    v.v_phase_spec() is Open && !v.v_live(PacketKind::OneRtt) ==> (r matches Some(t) && t <= dl)
}

/// What the server does with a client Initial that matches no connection.
pub enum Admission {
    /// A new connection slot.
    New,
    /// A Retry packet (RFC 9000 §8.1.2), no state kept.
    Retry,
    /// Nothing: the table is full (the datagram is dropped and counted; RFC 9000 §5.2.2 lets a server drop what it
    /// cannot serve).
    Refuse,
}

/// bind-retry's threshold (ruling CONN-IF2-R7): from 8 connections mid-handshake, a token-less Initial gets a Retry
/// before it costs a signature (P-256 about 15 ms, RSA-4096 45 ms each: 8 queued is 0.1 to 0.4 s of CPU).
pub open spec fn retry_hs_at() -> nat {
    8
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//# Upon receiving the client's Initial packet, the server can request
//# address validation by sending a Retry packet (Section 17.2.5)
//# containing a token.
/// bind-maxconns, bind-retry, cat-C10: `live` slots in use out of `cap`, `hs` of them mid-handshake; `token_ok` the
/// Initial carries a valid Retry token for its address. A validated Initial (valid token) is never answered with a
/// Retry (RFC 9000 §8.1.2 allows one Retry per connection attempt).
pub open spec fn admission_spec(hs: nat, live: nat, cap: nat, token_ok: bool) -> Admission {
    if live >= cap {
        Admission::Refuse
    } else if !token_ok && hs >= retry_hs_at() {
        Admission::Retry
    } else {
        Admission::New
    }
}

/// RFC 9001 §5.8's Retry integrity key and nonce (QUIC version 1).
pub open spec fn retry_key() -> Seq<u8> {
    seq![0xbeu8, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a, 0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e]
}

pub open spec fn retry_nonce() -> Seq<u8> {
    seq![0x46u8, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb]
}

/// A connection ID with its length byte.
pub open spec fn lv(c: Seq<u8>) -> Seq<u8> {
    seq![c.len() as u8] + c
}

/// A Retry packet without its tag (RFC 9000 §17.2.5): first byte 0xf0 (long header, fixed bit, type Retry, unused bits
/// zero), version 1, the client's SCID as DCID, our new SCID, the token.
pub open spec fn retry_head(dcid: Seq<u8>, scid: Seq<u8>, token: Seq<u8>) -> Seq<u8> {
    seq![0xf0u8, 0x00, 0x00, 0x00, 0x01] + lv(dcid) + lv(scid) + token
}

/// `rfc_retry_packet`'s length: 5 bytes, two connection IDs with their length bytes, the token (expiry 8, the original
/// DCID with its length byte, HMAC 32) and the 16-byte tag; at most 124.
pub open spec fn retry_packet_len(dcid: Seq<u8>, scid: Seq<u8>, odcid: Seq<u8>) -> nat {
    64 + dcid.len() + scid.len() + odcid.len()
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.8
//# The Retry Integrity Tag is a 128-bit field that is computed as the
//# output of AEAD_AES_128_GCM [AEAD] used with the following inputs:
/// The Retry packet: its head, then the tag, AES-128-GCM over the pseudo-packet (ODCID with its length, then the head)
/// with an empty plaintext (RFC 9001 §5.8).
pub open spec fn rfc_retry_packet(dcid: Seq<u8>, scid: Seq<u8>, token: Seq<u8>, odcid: Seq<u8>) -> Seq<u8> {
    let h = retry_head(dcid, scid, token);
    h + crypto::gcm::spec_gcm_seal(retry_key(), retry_nonce(), lv(odcid) + h, Seq::empty())
}

/// 8 bytes big-endian.
pub open spec fn be64(x: u64) -> Seq<u8> {
    Seq::new(8, |i: int| ((x as int / pow256((7 - i) as nat)) % 256) as u8)
}

pub open spec fn pow256(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        256 * pow256((n - 1) as nat)
    }
}

/// What a Retry token's MAC covers: the token's own bytes before the MAC, then the client's address bytes. It determines
/// all three (`admission::lemma_mac_input_inj`): the DCID carries its length and the address is the rest, of any length.
pub open spec fn retry_mac_input(expiry: u64, addr: Seq<u8>, odcid: Seq<u8>) -> Seq<u8> {
    be64(expiry) + lv(odcid) + addr
}

/// The Retry token (ruling CONN-IF2-R7, the server's own format; RFC 9000 §8.1.4 leaves it to the server): its expiry,
/// the original DCID with its length, then HMAC-SHA256 under the server's token key over those bytes and the client's
/// address (`retry_mac_input`), so a token validates only the address it was sent to (RFC 9000 §8.1.2, §8.1.4). It does not bind the Retry's Source Connection ID (quinn's does): `token_valid` accepts it on an Initial
/// with any DCID. A connection accepted then sends that DCID as retry_source_connection_id (`conn_accept_tp`), and
/// comparing it with the Retry's is the client's check (RFC 9000 §7.3).
pub open spec fn retry_token(key: Seq<u8>, expiry: u64, addr: Seq<u8>, odcid: Seq<u8>) -> Seq<u8> {
    be64(expiry) + lv(odcid) + crypto::hmac::spec_hmac_sha256(key, retry_mac_input(expiry, addr, odcid))
}

/// A token's validity at `now` for `addr`: the original DCID it carries if it is one of ours, unexpired.
pub open spec fn token_valid(key: Seq<u8>, tok: Seq<u8>, addr: Seq<u8>, now: u64) -> Option<Seq<u8>> {
    if exists|e: u64, o: Seq<u8>| o.len() <= 20 && now < e && tok == retry_token(key, e, addr, o) {
        let (e, o) = choose|e: u64, o: Seq<u8>| o.len() <= 20 && now < e && tok == retry_token(key, e, addr, o);
        Some(o)
    } else {
        None
    }
}

/// A client Initial's Destination and Source Connection IDs and its token (RFC 9000 §17.2.2), from its first packet's
/// header.
pub open spec fn initial_of(d: Seq<u8>) -> Option<(Seq<u8>, Seq<u8>, Seq<u8>)> {
    match crate::header::rfc_long_header(d) {
        Some(crate::header::SpecHeader::Long { ty: crate::header::LongType::Initial, dcid, scid, token, .. }) => Some(
            (dcid, scid, token),
        ),
        _ => None,
    }
}

/// The transport parameters `tp` a connection starts from, out of the server's `params`: after a Retry whose token
/// carried `od`, with original_destination_connection_id `od` (`tp_odcid`, `tp_retry_scid`); else `params`.
pub open spec fn tp_for(tp: crate::tp::TransportParams, params: crate::tp::TransportParams, od: Option<Seq<u8>>) -> bool {
    match od {
        None => tp == params,
        Some(o) => tp@ == (crate::tp::SpecTp { original_destination_connection_id: Some(o), ..params@ }),
    }
}

/// The time a Retry sent at `now` is stamped with: `now`, or the last time whose expiry a u64 holds.
pub open spec fn retry_stamp(now: u64) -> u64 {
    if now <= u64::MAX - retry_ttl_us() {
        now
    } else {
        (u64::MAX - retry_ttl_us()) as u64
    }
}

/// A Retry token lives 10 s (ruling CONN-IF2-R7: one handshake attempt, as `hs_timeout_us`).
pub open spec fn retry_ttl_us() -> u64 {
    10_000_000
}

/// aud-s6, sc-cf-path-evict: the path a full table may evict for a new one: present, not the active path, not
/// validated. Its amplification trace moves to the table's retired log (ghost), so `amp_ok` still holds of every trace
/// a path ever had (RFC 9000 §8.1 per path instance; a returning address starts a fresh trace with nothing received).
pub open spec fn evict_ok(ps: Paths, victim: PathId) -> bool {
    &&& ps.has(victim)
    &&& victim != ps.active_spec()
    &&& !(ps.state_spec(victim) is Validated)
}

/// The victim: the first evictable path in the table's order (its oldest; ruling CONN-IF2-R8), if any. A table with
/// none refuses the new path (dropped and counted).
pub open spec fn first_evictable(ids: Seq<PathId>, ps: Paths) -> Option<PathId>
    decreases ids.len(),
{
    if ids.len() == 0 {
        None
    } else if evict_ok(ps, ids[0]) {
        Some(ids[0])
    } else {
        first_evictable(ids.drop_first(), ps)
    }
}

/// A usable fallback: present and validated.
pub open spec fn usable(ps: Paths, q: PathId) -> bool {
    ps.has(q) && ps.state_spec(q) is Validated
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// `fall_back`'s target, the most recent usable path of the validation history `hist`
/// (oldest first; `Paths::hist_spec`, at most MAX_PATHS).
pub open spec fn fallback_target(hist: Seq<PathId>, ps: Paths) -> Option<PathId>
    decreases hist.len(),
{
    if hist.len() == 0 {
        None
    } else if usable(ps, hist.last()) {
        Some(hist.last())
    } else {
        fallback_target(hist.drop_last(), ps)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# If an endpoint has no state about the last validated peer address, it
//# MUST close the connection silently by discarding all connection
//# state.
/// The only states in which a failed validation may close the connection instead of reverting: no path is usable, or
/// `fallback_target` has no connection ID and no active peer CID (`e`) is unused, so nothing may be sent to it (§9.5).
pub open spec fn no_fallback(ps: Paths, e: Seq<crate::cid::PeerEntry>) -> bool {
    match fallback_target(ps.hist_spec(), ps) {
        Some(v) => ps.path(v).dcid is None && forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).3,
        None => forall|q: PathId| #[trigger] ps.has(q) ==> !crate::path::usable(ps.path(q)),
    }
}

/// Non-vacuity witnesses: below `cap` with handshakes queued, a token-less Initial is retried, a validated one admitted;
/// at `cap` everything is refused.
pub proof fn lemma_admission_spec_rejects()
    ensures
        admission_spec(8, 10, 102, false) is Retry,
        admission_spec(8, 10, 102, true) is New,
        admission_spec(0, 102, 102, true) is Refuse,
        admission_spec(7, 10, 102, false) is New,
{
}

/// `fallback_target` prefers the newest usable entry and skips unusable ones.
pub proof fn lemma_fallback_target_rejects(ps: Paths, a: PathId, b: PathId)
    requires
        usable(ps, a),
        !usable(ps, b),
    ensures
        fallback_target(seq![a, b], ps) == Some(a),
        fallback_target(Seq::<PathId>::empty(), ps) is None,
{
    let h = seq![a, b];
    assert(h.drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<PathId>::empty());
    reveal_with_fuel(fallback_target, 3);
}

} // verus!
