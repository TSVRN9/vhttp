//! RFC 9001 §5.3, §5.4, §5.7: what "this packet arrived" means over the bytes of a datagram. A datagram holds packets at the
//! offsets `packet_at` names (RFC 9000 §12.2). `opened_at` is one of them, its header read (RFC 9000 §17), its header protection
//! and AEAD removed by `rfc_unprotect` under one key pair, the one the Key Phase bit selects for a 1-RTT packet (RFC 9001 §6).
//! `lemma_walk_opened`: every packet the pipeline's walk (`rfc_open_datagram_kp`) hands the connection is such a packet, and so
//! is the one whose error ends the walk.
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

/// The walk's results are the datagram's packets.
#[verifier::opaque]
pub open spec fn walk_ok(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> bool {
    &&& forall|i: int| 0 <= i < ps.len() ==> opened_in(d, keys, kp, largest, #[trigger] ps[i])
    &&& e matches Some((c, h)) ==> refused_in(d, keys, kp, largest, c, h)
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
            &&& u.0 matches Ok((_, n)) ==> n > 0 && off + n < d.len() ==> u.1 == kp && packet_at(d, off + n)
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
    if u.0 matches Ok((_, n)) && n > 0 && off + n < d.len() {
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
        if let Ok((p, n)) = u.0 {
            assert(r0.1 is Some ==> n > 0 && off + n <= d.len());
            if n > 0 && off + n <= d.len() {
                let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
                if off + n < d.len() {
                    lemma_walk_from(d, off + n, keys, kp, u.2, largest, nn, now, pto);
                } else {
                    assert(r.0.len() == 0 && r.1 is None);
                }
                assert(r0.1 == r.1);
                assert forall|i: int| 0 <= i < r0.0.len() implies opened_in(d, keys, kp, largest, #[trigger] r0.0[i]) by {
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
}

/// Every packet the walk hands the connection, and the one it stops at, is one of the datagram's under a key held.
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

} // verus!
