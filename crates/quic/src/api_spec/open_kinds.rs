//! A packet opens only under its own level's keys: with an empty key slot, a datagram holds no packet of that space
//! (RFC 9001 §5, §4.9.1: a Handshake packet is processed only once TLS gave the handshake secrets).
#[cfg(verus_keep_ghost)]
use crate::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use crate::conn::space_idx;
#[cfg(verus_keep_ghost)]
use crate::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::protect::*;
#[cfg(verus_keep_ghost)]
use crate::walk_own::*;
use vstd::prelude::*;

verus! {

/// Each packet of `ps` is of a space with a key in `keys`.
pub open spec fn kinds_keyed(ps: Seq<SpecPlain>, keys: Seq<Option<SpecKeyPair>>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> keys[space_idx((#[trigger] ps[i]).kind)] is Some
}

proof fn lemma_open_from_kinds(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>)
    ensures
        kinds_keyed(open_from(d, off, keys, largest).0, keys),
    decreases d.len() - off,
{
    hide(rfc_open);
    if off < d.len() {
        let b = d.skip(off as int);
        let (_, n, _) = walk_step(b, rfc_unprotect(b, keys, largest));
        if !(n == 0 || off + n > d.len()) {
            lemma_open_from_kinds(d, off + n, keys, largest);
        }
    }
}

/// `rfc_open_datagram`'s packets.
pub proof fn lemma_open_datagram_kinds(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>)
    ensures
        kinds_keyed(rfc_open_datagram(d, keys, largest).packets, keys),
{
    hide(rfc_unprotect);
    if d.len() <= crate::aead::MAX_UDP_PAYLOAD {
        lemma_open_from_kinds(d, 0, keys, largest);
    }
}

proof fn lemma_unprotect_kp_kind(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat,
    largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Ok((Some(p), _)) ==> keys[space_idx(p.kind)] is Some,
{
}

proof fn lemma_open_from_kp_kinds(d: Seq<u8>, off: nat, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>,
    f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        kinds_keyed(open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).0, keys),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    if off < d.len() && !rx_over(kp, f) {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        lemma_unprotect_kp_kind(b, keys, kp, f, largest, nn, now, pto);
        let (_, n, _) = walk_step(b, u.0);
        if !(n == 0 || off + n > d.len()) {
            lemma_open_from_kp_kinds(d, off + n, keys, u.1, u.2, largest, nn, now, pto);
        }
    }
}

/// `rfc_open_datagram_kp`'s packets.
pub proof fn lemma_open_datagram_kp_kinds(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>,
    f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        kinds_keyed(rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets, keys),
{
    hide(rfc_unprotect_kp);
    hide(open_from_kp);
    if d.len() <= crate::aead::MAX_UDP_PAYLOAD {
        lemma_open_from_kp_kinds(d, 0, keys, kp, f, largest, nn, now, pto);
    }
}

/// A further pass's packet is of a space whose key is held.
pub proof fn lemma_next_kinds(w: crate::api_spec::passes::PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    ensures
        kinds_keyed(crate::api_spec::passes::open_next_kp(w, off, kp, f).0, w.keys),
{
    hide(rfc_unprotect_kp);
    lemma_unprotect_kp_kind(w.d.skip(off as int), w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
}

} // verus!
