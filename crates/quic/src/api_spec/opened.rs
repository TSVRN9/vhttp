//! RFC 9001 §5.3, §5.4, §5.7: what "this packet arrived" means over the bytes of a datagram. A datagram holds packets at the
//! offsets `packet_at` names (RFC 9000 §12.2). `opened_at` is one of them, its header read (RFC 9000 §17), its header protection
//! and AEAD removed by `rfc_unprotect` under one key pair, the one the Key Phase bit selects for a 1-RTT packet (RFC 9001 §6).
//! `lemma_walk_opened`: every packet the pipeline's walk (`rfc_open_datagram_kp`) hands the connection is such a packet, and so
//! is the one whose error it keeps for the end.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::p4d::*;
use super::p4d_pipe::*;
use crate::aead::{SpecKeyPair, SpecKeys, MAX_UDP_PAYLOAD};
use crate::cid::LOCAL_CID_LEN;
use crate::codes::KEY_UPDATE_ERROR;
#[cfg(verus_keep_ghost)]
use crate::conn::space_idx;
use crate::datagram::*;
use crate::frame::SpecFrame;
use crate::header::*;
use crate::payload::PacketKind;
use crate::protect::*;
#[cfg(verus_keep_ghost)]
use crate::walk_own::*;
#[cfg(verus_keep_ghost)]
use super::pipe_step::header_dcid;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Using the Length field, a sender can coalesce multiple QUIC packets
//# into one UDP datagram.
/// The offset of the packet after the one at `off`.
pub open spec fn packet_after(d: Seq<u8>, off: nat) -> nat {
    match rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { packet_end, .. }) if packet_end > 0 => off + packet_end,
        _ => d.len(),
    }
}

/// `off` is where packet `n` of `d` begins.
pub open spec fn nth_off(d: Seq<u8>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        packet_after(d, nth_off(d, (n - 1) as nat))
    }
}

pub open spec fn packet_at(d: Seq<u8>, off: nat) -> bool {
    off < d.len() && exists|n: nat| #[trigger] nth_off(d, n) == off
}

/// Header protection and AEAD removed from the packet at `off` of `d` under `key` alone, for packets of kind `k`, its packet
/// number decoded against `lg`.
pub open spec fn unprotected_at(d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair, lg: Option<u64>) -> Result<
    (Option<SpecPlain>, nat),
    (u64, SpecPlain),
> {
    rfc_unprotect(
        d.skip(off as int),
        Seq::new(3, |i: int| if i == space_idx(k) { Some(key) } else { None }),
        Seq::new(3, |i: int| lg),
    )
}

/// The key phase the packet at `off` of `d` selects.
pub open spec fn sel_at(v: SpecKeyPhase, d: Seq<u8>, off: nat, lg: Option<u64>) -> KeySel {
    let (b, o, hp) = (d.skip(off as int), 1 + LOCAL_CID_LEN as nat, v.cur.rx.hp);
    key_sel(v, kp_bit(b, o, hp), kp_pn(b, o, hp, lg))
}

/// The keys for the packet at `off` of `d`, of kind `k`: the space's, or, once there is a key phase, one of its phases'.
pub open spec fn keys_at(keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, d: Seq<u8>, off: nat, k: PacketKind, lg: Option<u64>) -> SpecKeyPair {
    if k is OneRtt && kp is Some {
        SpecKeyPair { rx: sel_keys(kp->Some_0, sel_at(kp->Some_0, d, off, lg)), tx: kp->Some_0.cur.tx }
    } else {
        keys[space_idx(k)]->Some_0
    }
}

/// `p` is the packet at `off` of `d`, opened under a key held.
pub open spec fn opened_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, p: SpecPlain) -> bool {
    let (k, lg) = (p.kind, largest[space_idx(p.kind)]);
    &&& packet_at(d, off)
    &&& keys[space_idx(k)] is Some
    &&& unprotected_at(d, off, k, keys_at(keys, kp, d, off, k, lg), lg) matches Ok((Some(q), _)) && q == p
}

/// The packet at `off` of `d` opens under a key held and is a connection error `c` (RFC 9000 §12.4), or KEY_UPDATE_ERROR: a second key
/// update before the first was acknowledged (RFC 9001 §6.2), or keys out of the packet numbers' order (§6.4, `kp_late`). `h` is its header and number.
pub open spec fn refused_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, c: u64, h: SpecPlain) -> bool {
    let (k, lg) = (h.kind, largest[space_idx(h.kind)]);
    let r = unprotected_at(d, off, k, keys_at(keys, kp, d, off, k, lg), lg);
    &&& packet_at(d, off)
    &&& keys[space_idx(k)] is Some
    &&& r == Err::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((c, h)) || {
        &&& c == KEY_UPDATE_ERROR && k is OneRtt && kp is Some && kp_refused(kp->Some_0, sel_at(kp->Some_0, d, off, lg), h.pn)
        &&& match r {
            Ok((Some(q), _)) => h == SpecPlain { frames: Seq::empty(), ..q },
            Ok((None, _)) => false,
            Err((_, q)) => h == q,
        }
    }
}

pub open spec fn opened_in(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, p: SpecPlain) -> bool {
    exists|off: nat| opened_at(d, off, keys, kp, largest, p)
}

pub open spec fn refused_in(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, c: u64, h: SpecPlain) -> bool {
    exists|off: nat| refused_at(d, off, keys, kp, largest, c, h)
}

/// The walk's results are the datagram's packets, and to the connection ID that its first packet has.
#[verifier::opaque]
pub open spec fn walk_ok(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> bool {
    &&& forall|i: int| 0 <= i < ps.len() ==> opened_in(d, keys, kp, largest, #[trigger] ps[i]) && first_id(d, ps[i].dcid)
    &&& e matches Some((c, h)) ==> refused_in(d, keys, kp, largest, c, h) && first_id(d, h.dcid)
}

/// Every packet the walk hands over, and its error's header, is one RFC 9000 §12.4 allows.
pub proof fn lemma_walk_wf(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
    requires
        walk_ok(d, keys, kp, largest, ps, e),
    ensures
        forall|i: int| 0 <= i < ps.len() ==> plain_wf(#[trigger] ps[i]),
        e matches Some((c, h)) ==> plain_wf(h) && (kp is None ==> c != KEY_UPDATE_ERROR),
{
    hide(rfc_unprotect);
    reveal(walk_ok);
    assert forall|i: int| 0 <= i < ps.len() implies plain_wf(#[trigger] ps[i]) by {
        let off = choose|off: nat| opened_at(d, off, keys, kp, largest, ps[i]);
        lemma_at_wf(d, off, keys, kp, largest, ps[i].kind);
    }
    if let Some((c, h)) = e {
        let off = choose|off: nat| refused_at(d, off, keys, kp, largest, c, h);
        lemma_at_wf(d, off, keys, kp, largest, h.kind);
    }
}

proof fn lemma_at_wf(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, k: PacketKind)
    ensures
        ({
            let lg = largest[space_idx(k)];
            let r = unprotected_at(d, off, k, keys_at(keys, kp, d, off, k, lg), lg);
            &&& r matches Ok((Some(q), _)) ==> plain_wf(q)
            &&& r matches Err((c, q)) ==> plain_wf(q) && c != KEY_UPDATE_ERROR
        }),
{
    let lg = largest[space_idx(k)];
    let key = keys_at(keys, kp, d, off, k, lg);
    lemma_unprotect_wf(d.skip(off as int), Seq::new(3, |i: int| if i == space_idx(k) { Some(key) } else { None }), Seq::new(3, |i: int| lg));
}

/// One packet's removal, and where the next begins; only a 1-RTT packet, which ends the datagram, moves the key phase.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_unprotect_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            &&& u.0 matches Ok((Some(p), _)) ==> opened_in(d, keys, kp, largest, p)
            &&& u.0 matches Err((c, h)) ==> refused_in(d, keys, kp, largest, c, h)
            &&& ({
                let n = walk_step(d.skip(off as int), u.0).1;
                n > 0 && off + n < d.len() ==> u.1 == kp && packet_at(d, off + n)
            })
        }),
{
    hide(rfc_open);
    hide(kp_rx_next);
    hide(kp_bit);
    hide(kp_pn);
    hide(nth_off);
    let b = d.skip(off as int);
    let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
    lemma_header_bounds(b);
    let j = choose|n: nat| #[trigger] nth_off(d, n) == off;
    let n = walk_step(b, u.0).1;
    if n > 0 && off + n < d.len() {
        reveal_with_fuel(nth_off, 2);
        assert(nth_off(d, j + 1) == packet_after(d, off));
        assert(rfc_header(b, LOCAL_CID_LEN as nat) is Some);
    }
    if let Ok((Some(p), _)) = u.0 {
        assert(opened_at(d, off, keys, kp, largest, p));
    }
    if let Err((c, h)) = u.0 {
        assert(refused_at(d, off, keys, kp, largest, c, h));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_walk_from(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        off < d.len() ==> packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            walk_ok(d, keys, kp, largest, r.0, r.1)
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(opened_in);
    hide(refused_in);
    hide(packet_at);
    reveal(walk_ok);
    let r0 = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
    if off < d.len() && !rx_over(kp, f) {
        lemma_unprotect_at(d, off, keys, kp, f, largest, nn, now, pto);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        let (p, n, e) = walk_own(d, walk_step(d.skip(off as int), u.0));
        if n > 0 && off + n <= d.len() {
            let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            if off + n < d.len() {
                lemma_walk_from(d, off + n, keys, kp, u.2, largest, nn, now, pto);
            } else {
                assert(r.0.len() == 0 && r.1 is None);
            }
            assert(r0.1 == last_error(e, r.1));
            assert forall|i: int| 0 <= i < r0.0.len() implies opened_in(d, keys, kp, largest, #[trigger] r0.0[i]) && first_id(d, r0.0[i].dcid) by {
                if p is Some {
                    assert(r0.0 == seq![p->Some_0] + r.0);
                    if i > 0 {
                        assert(r0.0[i] == r.0[i - 1]);
                    }
                }
            }
        }
    }
}

/// Every packet the walk hands the connection, and the one whose error it keeps, is one of the datagram's under a key held.
pub proof fn lemma_walk_opened(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0;
            walk_ok(d, keys, kp, largest, r.packets, r.error)
        }),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        if 0 < d.len() {
            assert(nth_off(d, 0) == 0);
        }
        lemma_walk_from(d, 0, keys, kp, f, largest, nn, now, pto);
    } else {
        reveal(walk_ok);
    }
}

// ---- Nothing is left out.

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers SHOULD ignore any subsequent packets with a different
//# Destination Connection ID than the first packet in the datagram.
/// The packet at `off` of `d` is to another connection ID than the first of `d`: the walk passes it by.
pub open spec fn passed_by(d: Seq<u8>, off: nat) -> bool {
    rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(h) && !first_id(d, header_dcid(h))
}

/// What a packet opens to, or its header in error, has its header's Destination Connection ID.
#[verifier::spinoff_prover]
pub proof fn lemma_dcid_at(d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair, lg: Option<u64>)
    ensures
        match unprotected_at(d, off, k, key, lg) {
            Ok((Some(p), _)) => passed_by(d, off) == !first_id(d, p.dcid),
            Ok((None, _)) => true,
            Err((_, h)) => passed_by(d, off) == !first_id(d, h.dcid),
        },
{
    hide(rfc_open);
    reveal(first_id);
}

/// So of a packet that lies there, by what opens it.
pub proof fn lemma_passed(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, c: u64, p: SpecPlain)
    ensures
        opened_at(d, off, keys, kp, largest, p) || refused_at(d, off, keys, kp, largest, c, p) ==> passed_by(d, off) == !first_id(d, p.dcid),
{
    hide(unprotected_at);
    hide(keys_at);
    hide(passed_by);
    let lg = largest[space_idx(p.kind)];
    lemma_dcid_at(d, off, p.kind, keys_at(keys, kp, d, off, p.kind, lg), lg);
}

/// The packet at `off` of `d` is a connection error.
pub open spec fn bad_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>) -> bool {
    exists|c: u64, h: SpecPlain| #[trigger] refused_at(d, off, keys, kp, largest, c, h)
}

/// `e` is the error of a packet at `off` of `d` or behind it.
pub open spec fn error_from(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, off: nat, e: Option<(u64, SpecPlain)>) -> bool {
    e matches Some((c, h)) && exists|q: nat| off <= q && #[trigger] refused_at(d, q, keys, kp, largest, c, h)
}

/// The packet at `off` of `d` opens under a key held, or is in error.
pub open spec fn opens_at(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, k: PacketKind) -> bool {
    &&& packet_at(d, off)
    &&& keys[space_idx(k)] is Some
    &&& match unprotected_at(d, off, k, keys_at(keys, kp, d, off, k, largest[space_idx(k)]), largest[space_idx(k)]) {
        Ok((Some(p), _)) => p.kind == k,
        Ok((None, _)) => false,
        Err((_, h)) => h.kind == k,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# The receiver of coalesced QUIC packets MUST
//# individually process each QUIC packet and separately acknowledge
//# them, as if they were received as the payload of different UDP
//# datagrams.
/// The walk leaves no packet out: each one of the datagram that opens is among `ps`, unless the walk stopped at the integrity limit (`over`, RFC
/// 9001 §6.6), or it is to another connection ID than the first (`passed_by`), or it is itself a connection error, and the error kept is its own or
/// that of one behind it.
#[verifier::opaque]
pub open spec fn walk_whole(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, over: bool) -> bool {
    forall|off: nat, k: PacketKind| #[trigger] opens_at(d, off, keys, kp, largest, k) ==> over || passed_by(d, off) || bad_at(d, off, keys, kp, largest) && error_from(d, keys, kp, largest, off, e)
        || exists|i: int| 0 <= i < ps.len() && opened_at(d, off, keys, kp, largest, #[trigger] ps[i])
}

/// The same, of the packets from `from` on.
spec fn whole_from(d: Seq<u8>, from: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>,
    e: Option<(u64, SpecPlain)>, over: bool) -> bool {
    &&& e is Some ==> error_from(d, keys, kp, largest, from, e)
    &&& forall|off: nat, k: PacketKind| from <= off && #[trigger] opens_at(d, off, keys, kp, largest, k) ==> over || passed_by(d, off) || bad_at(d, off, keys, kp, largest) && error_from(d, keys, kp, largest, off, e)
        || exists|i: int| 0 <= i < ps.len() && opened_at(d, off, keys, kp, largest, #[trigger] ps[i])
}

pub(super) proof fn lemma_after_bounds(d: Seq<u8>, off: nat)
    requires
        off <= d.len(),
    ensures
        off <= packet_after(d, off) <= d.len(),
        off < d.len() ==> off < packet_after(d, off),
{
    lemma_header_bounds(d.skip(off as int));
}

proof fn lemma_off_grows(d: Seq<u8>, m: nat, n: nat)
    requires
        m <= n,
    ensures
        nth_off(d, m) <= nth_off(d, n) <= d.len(),
    decreases n,
{
    if n > 0 {
        if m < n {
            lemma_off_grows(d, m, (n - 1) as nat);
        } else {
            lemma_off_grows(d, (n - 1) as nat, (n - 1) as nat);
        }
        lemma_after_bounds(d, nth_off(d, (n - 1) as nat));
    }
}

/// The packet behind the one at `off` begins no earlier than where that one ends.
pub(super) proof fn lemma_next_at(d: Seq<u8>, off: nat, next: nat)
    requires
        packet_at(d, off),
        packet_at(d, next),
        off < next,
    ensures
        packet_after(d, off) <= next,
{
    let i = choose|n: nat| #[trigger] nth_off(d, n) == off;
    let j = choose|n: nat| #[trigger] nth_off(d, n) == next;
    if j <= i {
        lemma_off_grows(d, j, i);
    }
    lemma_off_grows(d, i + 1, j);
    assert(nth_off(d, i + 1) == packet_after(d, off));
}

/// What opens under the space's key, or the one its Key Phase bit selects, is what the walk's own step gives, or that step is an error.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_step_opens(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64, k: PacketKind)
    requires
        opens_at(d, off, keys, kp, largest, k),
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            ||| u.0 is Err
            ||| u.0 matches Ok((Some(p), _)) && opened_at(d, off, keys, kp, largest, p)
        }),
{
    hide(rfc_open);
    hide(kp_rx_next);
    hide(kp_bit);
    hide(kp_pn);
    hide(nth_off);
}

#[verifier::spinoff_prover]
proof fn lemma_whole_from(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        off < d.len() ==> packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
            whole_from(d, off, keys, kp, largest, r.0, r.1, rx_over(r.2, r.3))
        }),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(opened_at);
    hide(refused_at);
    hide(opens_at);
    hide(rx_over);
    hide(passed_by);
    let r0 = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto);
    let over = rx_over(r0.2, r0.3);
    if off < d.len() && !rx_over(kp, f) {
        lemma_unprotect_is(d, off, keys, kp, f, largest, nn, now, pto);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        let n = walk_step(d.skip(off as int), u.0).1;
        if off + n < d.len() {
            lemma_whole_from(d, off + n, keys, kp, u.2, largest, nn, now, pto);
        }
        let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
        assert(r0.1 is Some ==> error_from(d, keys, kp, largest, off, r0.1));
        assert(u.0 is Err && !passed_by(d, off) ==> r0.1 is Some) by {
            if let Err((c, h)) = u.0 {
                lemma_passed(d, off, keys, kp, largest, c, h);
            }
        }
    }
    assert forall|at: nat, k: PacketKind| off <= at && #[trigger] opens_at(d, at, keys, kp, largest, k) implies over || passed_by(d, at) || bad_at(d, at, keys, kp, largest) && error_from(d, keys, kp, largest, at, r0.1)
        || exists|i: int| 0 <= i < r0.0.len() && opened_at(d, at, keys, kp, largest, #[trigger] r0.0[i]) by {
        assert(packet_at(d, at)) by {
            reveal(opens_at);
        }
        if !rx_over(kp, f) {
            lemma_unprotect_is(d, off, keys, kp, f, largest, nn, now, pto);
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            let (p, n, e) = walk_own(d, walk_step(d.skip(off as int), u.0));
            let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
            if at == off {
                if let Err((c, h)) = u.0 {
                    assert(refused_at(d, off, keys, kp, largest, c, h));
                } else {
                    lemma_step_opens(d, off, keys, kp, f, largest, nn, now, pto, k);
                    let q = u.0->Ok_0.0->0;
                    lemma_passed(d, off, keys, kp, largest, 0, q);
                    if !passed_by(d, off) {
                        assert(p == Some(q));
                        assert(r0.0[0] == q);
                    }
                }
            } else {
                lemma_next_at(d, off, at);
                if !over && !passed_by(d, at) && !(bad_at(d, at, keys, kp, largest) && error_from(d, keys, kp, largest, at, r.1)) {
                    let i = choose|i: int| 0 <= i < r.0.len() && opened_at(d, at, keys, kp, largest, #[trigger] r.0[i]);
                    let j = if p is Some { i + 1 } else { i };
                    assert(r0.0[j] == r.0[i]);
                }
            }
        }
    }
}

/// The walk's step: its error is the packet's, and after it too it goes on at the next packet, with the key phase as it was.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_unprotect_is(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        packet_at(d, off),
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            &&& u.0 matches Err((c, h)) ==> refused_at(d, off, keys, kp, largest, c, h)
            &&& ({
                let n = walk_step(d.skip(off as int), u.0).1;
                n > 0 && off + n == packet_after(d, off) && (off + n < d.len() ==> u.1 == kp && packet_at(d, off + n))
            })
        }),
{
    hide(rfc_open);
    hide(kp_rx_next);
    hide(kp_bit);
    hide(kp_pn);
    hide(nth_off);
    let b = d.skip(off as int);
    lemma_header_bounds(b);
    let j = choose|n: nat| #[trigger] nth_off(d, n) == off;
    assert(nth_off(d, j + 1) == packet_after(d, off)) by {
        reveal_with_fuel(nth_off, 2);
    }
}

/// The walk over a whole datagram leaves nothing out.
pub proof fn lemma_walk_whole(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>,
    nn: SpecKeyPair, now: u64, pto: u64)
    requires
        d.len() <= MAX_UDP_PAYLOAD,
        keys.len() == 3,
        largest.len() == 3,
    ensures
        ({
            let r = rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto);
            walk_whole(d, keys, kp, largest, r.0.packets, r.0.error, rx_over(r.1, r.2))
        }),
{
    reveal(walk_whole);
    if 0 < d.len() {
        assert(nth_off(d, 0) == 0);
    }
    lemma_whole_from(d, 0, keys, kp, f, largest, nn, now, pto);
}

} // verus!
