//! CONN-IF-2, Phase 10a's interface (spec only): admission and bounds.
//! - a handshake deadline set once at accept (`hs_deadline`), never refreshed; at it an incomplete handshake
//!   ends silently (`hs_timeout_step`, ruling CONN-IF2-R6), and `next_timeout` covers it (`hs_covered`, one more term
//!   in `open_timeout`).
//! - a client Initial that matches no connection is admitted, answered with a
//!   Retry (RFC 9000 §8.1.2) or refused, by `admission_spec`; the Retry packet and token are `rfc_retry_packet` and
//!   `retry_token` (ruling CONN-IF2-R7).
//! - aud-s6, sc-cf-path-evict: the victim a full path table may evict (`evict_ok`).
//! - RFC 9000 §9.3.2: `fall_back`'s target is the most recent usable validated path, or, with no connection ID left for it, the most recent that
//!   has one (`fallback_home`).
//! - Transmit termination: the decreasing measure is `v_poll_left`, a clause of `conn_step_poll_transmit`
//!   (conn/poll_term.rs bounds it).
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
    /// Nothing: the table is full, or the token is `Token::Stale` (the datagram is dropped and counted; RFC 9000 §5.2.2
    /// lets a server drop what it cannot serve).
    Refuse,
}

/// The Retry threshold (ruling CONN-IF2-R7): from 8 connections mid-handshake, a token-less Initial gets a Retry
/// before it costs a signature (P-256 about 15 ms, RSA-4096 45 ms each: 8 queued is 0.1 to 0.4 s of CPU).
pub open spec fn retry_hs_at() -> nat {
    8
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//# Upon receiving the client's Initial packet, the server can request
//# address validation by sending a Retry packet (Section 17.2.5)
//# containing a token.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//# In response to processing an Initial packet containing a token that
//# was provided in a Retry packet, a server cannot send another Retry
//# packet; it can only refuse the connection or permit it to proceed.
/// `live` slots in use out of `cap`, `hs` of them mid-handshake; `t` what the Initial's token is
/// (`token_check`). Only an Initial without a token of ours gets a Retry; one of ours that is no longer good, or came
/// from another address, is refused.
pub open spec fn admission_spec(hs: nat, live: nat, cap: nat, t: Token<Seq<u8>>) -> Admission {
    if live >= cap || t is Stale {
        Admission::Refuse
    } else if t is NotOurs && hs >= retry_hs_at() {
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

/// A connection ID, or a client address, with its length byte.
pub open spec fn lv(c: Seq<u8>) -> Seq<u8> {
    seq![c.len() as u8] + c
}

/// A Retry packet without its tag (RFC 9000 §17.2.5): first byte 0xf0 (long header, fixed bit, type Retry, unused bits
/// zero), version 1, the client's SCID as DCID, our new SCID, the token.
pub open spec fn retry_head(dcid: Seq<u8>, scid: Seq<u8>, token: Seq<u8>) -> Seq<u8> {
    seq![0xf0u8, 0x00, 0x00, 0x00, 0x01] + lv(dcid) + lv(scid) + token
}

/// `rfc_retry_packet`'s length: 5 bytes, two connection IDs with their length bytes, the token (expiry 8, the original
/// DCID and the address with their length bytes, HMAC 32) and the 16-byte tag; at most 157.
pub open spec fn retry_packet_len(dcid: Seq<u8>, scid: Seq<u8>, odcid: Seq<u8>, addr: Seq<u8>) -> nat {
    65 + dcid.len() + scid.len() + odcid.len() + addr.len()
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

/// What a Retry token's MAC covers, and the token's own bytes before it: the expiry, the original DCID and the client's
/// address. It determines all three (`admission::lemma_mac_input_inj`): the last two carry their lengths.
pub open spec fn retry_mac_input(expiry: u64, addr: Seq<u8>, odcid: Seq<u8>) -> Seq<u8> {
    be64(expiry) + lv(odcid) + lv(addr)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.4
//# An address validation token MUST be difficult to guess.
/// The Retry token (ruling CONN-IF2-R7, the server's own format; RFC 9000 §8.1.4 leaves it to the server): its expiry,
/// the original DCID and the client's address with their lengths, then HMAC-SHA256 under the server's token key over
/// those bytes, so a token validates only the address it was sent to (RFC 9000 §8.1.2, §8.1.4), and one that comes from
/// another address is still known as ours. It does not bind the Retry's Source Connection ID (quinn's does):
/// `token_check` accepts it on an Initial with any DCID. A connection accepted then sends that DCID as
/// retry_source_connection_id (`conn_accept_tp`), and comparing it with the Retry's is the client's check (RFC 9000
/// §7.3).
pub open spec fn retry_token(key: Seq<u8>, expiry: u64, addr: Seq<u8>, odcid: Seq<u8>) -> Seq<u8> {
    let m = retry_mac_input(expiry, addr, odcid);
    m + crypto::hmac::spec_hmac_sha256(key, m)
}

/// What a client Initial's token is to the server, `D` the original DCID a valid one carries.
pub enum Token<D> {
    /// No token, or none of ours: it counts as none (RFC 9000 §8.1.3). A token we sent before a restart is one of these:
    /// its key is gone, so nothing tells it from any other bytes.
    NotOurs,
    /// Ours, for this address, unexpired.
    Valid(D),
    /// Ours, but expired or sent to another address: the client had its Retry (RFC 9000 §8.1.2).
    Stale,
}

/// `tok` is the token a Retry to `addr` for the original DCID `o` carries, expiring at `e`.
pub open spec fn is_token(key: Seq<u8>, tok: Seq<u8>, e: u64, addr: Seq<u8>, o: Seq<u8>) -> bool {
    o.len() <= 20 && addr.len() <= 32 && tok == retry_token(key, e, addr, o)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.1
//# A token sent in a NEW_TOKEN frame or a Retry packet MUST be
//# constructed in a way that allows the server to identify how it was
//# provided to a client.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.4
//# To protect against such attacks, servers MUST ensure that
//# replay of tokens is prevented or limited.
/// What token `tok` from `addr` is at `now`. A token of ours came in a Retry: no NEW_TOKEN is ever sent. It is accepted from
/// the one address it was sent to, until it expires.
pub open spec fn token_check(key: Seq<u8>, tok: Seq<u8>, addr: Seq<u8>, now: u64) -> Token<Seq<u8>> {
    if exists|e: u64, a: Seq<u8>, o: Seq<u8>| #[trigger] is_token(key, tok, e, a, o) {
        let (e, a, o) = choose|e: u64, a: Seq<u8>, o: Seq<u8>| #[trigger] is_token(key, tok, e, a, o);
        if now < e && a == addr {
            Token::Valid(o)
        } else {
            Token::Stale
        }
    } else {
        Token::NotOurs
    }
}

/// An exec check's result as `token_check`'s.
pub open spec fn token_view(t: Token<Vec<u8>>) -> Token<Seq<u8>> {
    match t {
        Token::NotOurs => Token::NotOurs,
        Token::Valid(o) => Token::Valid(o@),
        Token::Stale => Token::Stale,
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

/// aud-s6, sc-cf-path-evict: a path a full table may evict for a new one: present, not the active path, and not the
/// last one validated, the fallback of §9.3.2. Its amplification trace moves to the table's retired log (ghost), so
/// `amp_ok` still holds of every trace a path ever had (RFC 9000 §8.1 per path instance; a returning address starts a
/// fresh trace with nothing received).
pub open spec fn evict_ok(ps: Paths, victim: PathId) -> bool {
    &&& ps.has(victim)
    &&& victim != ps.active_spec()
    &&& ps.last_validated_spec() != Some(victim)
}

/// The first evictable path in the table's order (its oldest; ruling CONN-IF2-R8), if any.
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

/// The first evictable path not validated.
pub open spec fn first_unproved(ids: Seq<PathId>, ps: Paths) -> Option<PathId>
    decreases ids.len(),
{
    if ids.len() == 0 {
        None
    } else if evict_ok(ps, ids[0]) && !(ps.state_spec(ids[0]) is Validated) {
        Some(ids[0])
    } else {
        first_unproved(ids.drop_first(), ps)
    }
}

/// The victim: the oldest evictable path not validated, else the oldest evictable one. A client that moves validates
/// each path it moves to, so a table that spared every validated path would shut it out.
pub open spec fn victim(ps: Paths) -> Option<PathId> {
    match first_unproved(ps.ids(), ps) {
        Some(v) => Some(v),
        None => first_evictable(ps.ids(), ps),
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
/// (oldest first; `Paths::hist_spec`, at most MAX_PATHS). A path that the client came back to is its newest again: `conn_paths::went_there`.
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

/// The peer has left no connection ID of `e` unused.
pub open spec fn all_used(e: Seq<crate::cid::PeerEntry>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).3
}

/// Some path was given `c`, at some time.
pub open spec fn given_once(ps: Paths, c: Seq<u8>) -> bool {
    exists|q: PathId| #[trigger] crate::api_spec::cid_hist::cid_held(ps, q, c)
}

/// Every connection ID of `e` was given to some path.
pub open spec fn all_given(ps: Paths, e: Seq<crate::cid::PeerEntry>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> given_once(ps, (#[trigger] e[i]).1@)
}

/// Every connection ID of `e` that the peer issued once is some path's now.
pub open spec fn all_held(ps: Paths, e: Seq<crate::cid::PeerEntry>, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>) -> bool {
    forall|i: int| 0 <= i < e.len() && crate::api_spec::cid_hist::cid_once(rc, (#[trigger] e[i]).1@) ==> exists|r: PathId| #[trigger] ps.has(r)
        && ps.path(r).dcid == Some(e[i].1@)
}

/// Every path but `but` has the ID it has now in its record. Of a connection that may still send, every path has (`ids_logged`); one
/// closed silently for want of an ID gave its active path one that it never sends with, and that the record does not take.
#[verifier::opaque]
pub open spec fn records_but(ps: Paths, but: PathId) -> bool {
    forall|q: PathId| #[trigger] ps.has(q) && q != but && ps.path(q).dcid is Some ==> crate::api_spec::cid_hist::cid_held(ps, q, ps.path(q).dcid->0)
}

/// It stands where every other path of `b` was one of `a` with the same record, and has its ID or none.
pub proof fn lemma_records_kept(a: Paths, b: Paths, but: PathId)
    requires
        records_but(a, but),
        forall|q: PathId| #[trigger] b.has(q) && q != but && b.path(q).dcid is Some ==> a.has(q) && b.path(q).dcid == a.path(q).dcid
            && b.path(q).dcids == a.path(q).dcids,
    ensures
        records_but(b, but),
{
    reveal(records_but);
    assert forall|q: PathId| #[trigger] b.has(q) && q != but && b.path(q).dcid is Some implies crate::api_spec::cid_hist::cid_held(
        b, q, b.path(q).dcid->0) by {
        assert(crate::api_spec::cid_hist::cid_held(a, q, a.path(q).dcid->0));
    }
}

/// An ID of `e` marked used, not the current one `cur` and issued once, is some path's now.
pub open spec fn held_but_current(ps: Paths, e: Seq<crate::cid::PeerEntry>, cur: u64, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>) -> bool {
    forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && e[i].0 != cur && crate::api_spec::cid_hist::cid_once(rc, e[i].1@)
        ==> exists|r: PathId| #[trigger] ps.has(r) && ps.path(r).dcid == Some(e[i].1@)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// What the record of the paths has of the client's IDs: each packet sent under one with octets went under one its path was given; while anything may be
/// sent (`!closed`), a path's record has the ID it has now; and the paths that held one, issued once and not empty, are joined by the
/// client's reuse of ours.
#[verifier::opaque]
pub open spec fn ids_logged(ps: Paths, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>, closed: bool, log: Seq<crate::datagram::SpecOutDatagram>) -> bool {
    &&& forall|k: int, i: int| 0 <= k < log.len() && 0 <= i < log[k].packets.len() && log[k].packets[i].dcid.len() > 0
        ==> crate::api_spec::cid_hist::cid_held(
        ps,
        log[k].path,
        (#[trigger] log[k].packets[i]).dcid,
    )
    &&& !closed ==> forall|p: PathId| #[trigger] ps.has(p) && ps.path(p).dcid is Some ==> crate::api_spec::cid_hist::cid_held(ps, p, ps.path(p).dcid->0)
    &&& forall|c: Seq<u8>| crate::api_spec::cid_hist::cid_tied(rc, c) ==> #[trigger] crate::api_spec::cid_hist::cid_joined(ps, c)
}

/// `ids_logged` of a connection with one path, which has no ID, and nothing sent under one with octets.
pub proof fn lemma_ids_logged_new(ps: Paths, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>, closed: bool, log: Seq<crate::datagram::SpecOutDatagram>)
    requires
        ps.ids() == seq![0u64],
        ps.retired_spec() == Map::<PathId, crate::path::SpecPath>::empty(),
        ps.path(0).dcid is None,
        forall|k: int, i: int| 0 <= k < log.len() && 0 <= i < log[k].packets.len() ==> (#[trigger] log[k].packets[i]).dcid.len() == 0,
    ensures
        ids_logged(ps, rc, closed, log),
{
    reveal(ids_logged);
    assert forall|p: PathId| #[trigger] ps.ever(p) implies p == 0 by {
        if ps.has(p) {
            assert(ps.ids().contains(p));
        }
    }
    assert forall|p: PathId| #[trigger] ps.has(p) implies ps.path(p).dcid is None by {
        assert(ps.ever(p));
    }
    assert forall|c: Seq<u8>| crate::api_spec::cid_hist::cid_tied(rc, c) implies #[trigger] crate::api_spec::cid_hist::cid_joined(ps, c) by {
        reveal(crate::api_spec::cid_hist::cid_joined);
        assert forall|s: spec_fn(PathId) -> bool, p: PathId, q: PathId| !#[trigger] crate::api_spec::cid_hist::cid_parted(ps, c, s, p, q) by {
            if crate::api_spec::cid_hist::cid_parted(ps, c, s, p, q) {
                assert(ps.ever(p) && ps.ever(q));
                assert(p == 0 && q == 0);
            }
        }
    }
}

/// `fallback_target` among the paths that had a connection ID to send under in `o`, the table before the step.
pub open spec fn homed_target(hist: Seq<PathId>, ps: Paths, o: Paths) -> Option<PathId>
    decreases hist.len(),
{
    if hist.len() == 0 {
        None
    } else if usable(ps, hist.last()) && o.path(hist.last()).dcid is Some {
        Some(hist.last())
    } else {
        homed_target(hist.drop_last(), ps, o)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
/// Where the connection reverts to: the last validated path, which takes an unused connection ID if it has none. Only when none is
/// unused, so that nothing can be sent to a path without one, the last validated path that has one. Who had an ID (`o`) and which were
/// unused (`e`) is asked of the state before the step: a server that spends the last unused ID elsewhere, or takes the ID away from the
/// last validated path, and then finds none for it has no excuse.
pub open spec fn fallback_home(ps: Paths, o: Paths, e: Seq<crate::cid::PeerEntry>) -> Option<PathId> {
    if all_used(e) {
        homed_target(ps.hist_spec(), ps, o)
    } else {
        fallback_target(ps.hist_spec(), ps)
    }
}

/// No path that is usable had an ID in `o`, the table before the step, and none of `e`, the IDs then, was unused: nothing to revert to,
/// and not for what the step itself did (`no_fallback` asks the same of the state after it).
pub open spec fn none_before(ps: Paths, o: Paths, e: Seq<crate::cid::PeerEntry>) -> bool {
    forall|q: PathId| #[trigger] ps.has(q) && crate::path::usable(ps.path(q)) ==> o.path(q).dcid is None && all_used(e)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# If an endpoint has no state about the last validated peer address, it
//# MUST close the connection silently by discarding all connection
//# state.
/// The only states in which a failed validation may close the connection instead of reverting: no usable path has a connection ID
/// and, if there is a usable path, the peer left none unused, so nothing may be sent there (§9.5). And that is the peer's doing: it
/// has retired each ID that the handshake's path `h` was given. An ID the server itself took from `h` for a path that proved nothing
/// excuses no close.
pub open spec fn no_fallback(ps: Paths, ids: crate::cid::PeerCids, h: PathId) -> bool {
    &&& forall|q: PathId| #[trigger] ps.has(q) && crate::path::usable(ps.path(q)) ==> ps.path(q).dcid is None && all_used(ids.entries())
    &&& super::home_ids::by_handshake(ps, h) ==> super::home_ids::taken_back(ps, ids.entries(), ids.received_cids(), h)
}

/// Refused: a close while a usable path has an ID, or one is unused for it, or while an ID that the handshake's path was given is still
/// good, whoever holds it now.
pub proof fn lemma_no_fallback_rejects(ps: Paths, ids: crate::cid::PeerCids, h: PathId, q: PathId, i: int)
    requires
        0 <= i < ids.entries().len(),
        ({
            ||| ps.has(q) && crate::path::usable(ps.path(q)) && (ps.path(q).dcid is Some || !ids.entries()[i].3)
            ||| super::home_ids::by_handshake(ps, h) && super::cid_hist::cid_held(ps, h, ids.entries()[i].1@) && super::cid_hist::cid_once(
                ids.received_cids(),
                ids.entries()[i].1@,
            )
        }),
    ensures
        !no_fallback(ps, ids, h),
{
}

/// `fallback_home` passes over the last validated path `b` only when it had no ID and none was unused before the step.
pub proof fn lemma_fallback_home_rejects(ps: Paths, o: Paths, e: Seq<crate::cid::PeerEntry>, a: PathId, b: PathId)
    requires
        ps.hist_spec() == seq![a, b],
        usable(ps, b),
        o.path(b).dcid is Some || !all_used(e),
    ensures
        fallback_home(ps, o, e) == Some(b),
{
    assert(seq![a, b].last() == b);
}

/// Non-vacuity witnesses: below `cap` with handshakes queued, a token-less Initial is retried, a validated one admitted;
/// at `cap` everything is refused.
pub proof fn lemma_admission_spec_rejects()
    ensures
        admission_spec(8, 10, 102, Token::NotOurs) is Retry,
        admission_spec(8, 10, 102, Token::Valid(Seq::empty())) is New,
        admission_spec(8, 10, 102, Token::Stale) is Refuse,
        admission_spec(0, 102, 102, Token::Valid(Seq::empty())) is Refuse,
        admission_spec(7, 10, 102, Token::NotOurs) is New,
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
