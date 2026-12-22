//! RFC 9001 §5.3, §5.4, §5.7: what "this packet arrived" means over the bytes of a datagram. `opens` is one packet of one
//! datagram, its header read (RFC 9000 §17), its header protection and AEAD removed under one key. `lemma_walk_opened`: every
//! packet the pipeline's walk (`rfc_open_datagram_kp`) hands the connection is such a packet, under a key held when the
//! datagram came.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::p4d::*;
use super::p4d_pipe::*;
use crate::aead::{SpecKeyPair, SpecKeys, MAX_UDP_PAYLOAD};
use crate::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use crate::conn::space_idx;
use crate::datagram::*;
use crate::frame::SpecFrame;
use crate::header::*;
use crate::payload::PacketKind;
use crate::protect::*;

verus! {

/// The packet number space's keys open packet `p` at byte `off` of datagram `d`: `d`'s bytes there are a header of `p`'s
/// kind and connection IDs, and what follows is `p`'s frames under `key`. `largest`: the packet number expected before it.
pub open spec fn opens(d: Seq<u8>, off: nat, key: SpecKeys, largest: Option<u64>, p: SpecPlain) -> bool {
    &&& off < d.len()
    &&& match rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
            &&& ty is Initial && p.kind is Initial || ty is Handshake && p.kind is Handshake
            &&& p.dcid == dcid && p.scid == scid && p.token == token
            &&& rfc_open(d.skip(off as int).take(packet_end as int), p.kind, pn_offset, key, largest) == Some(
                (p.pn, Ok::<Seq<SpecFrame>, u64>(p.frames)),
            )
        },
        Some(SpecHeader::Short { dcid, pn_offset }) => {
            &&& p.kind is OneRtt
            &&& p.dcid == dcid
            &&& rfc_open(d.skip(off as int), p.kind, pn_offset, key, largest) == Some(
                (p.pn, Ok::<Seq<SpecFrame>, u64>(p.frames)),
            )
        },
        _ => false,
    }
}

/// A receive key held for packets of kind `k`: the space's, or, once there is a key phase, one of its phases' (RFC 9001 §6.5).
pub open spec fn rx_key_held(keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, k: PacketKind, key: SpecKeys) -> bool {
    &&& keys[space_idx(k)] is Some
    &&& if k is OneRtt && kp is Some {
        ||| key == sel_keys(kp->Some_0, KeySel::Cur)
        ||| key == sel_keys(kp->Some_0, KeySel::Next)
        ||| kp->Some_0.prev_rx is Some && key == sel_keys(kp->Some_0, KeySel::Prev)
    } else {
        key == keys[space_idx(k)]->Some_0.rx
    }
}

/// `p` is a packet of `d` under a key held.
pub open spec fn opened_in(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, p: SpecPlain) -> bool {
    exists|off: nat, key: SpecKeys, largest: Option<u64>| #[trigger] opens(d, off, key, largest, p) && rx_key_held(
        keys,
        kp,
        p.kind,
        key,
    )
}

/// One packet's removal: what it opens is `opens`, and only a 1-RTT packet, which ends the datagram, moves the key phase.
proof fn lemma_unprotect_opened(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        off < d.len(),
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        ({
            let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
            &&& u.0 matches Ok((Some(p), _)) ==> opened_in(d, keys, kp, p)
            &&& u.0 matches Ok((_, n)) ==> u.1 == kp || off + n == d.len()
        }),
{
    hide(rfc_header);
    hide(rfc_open);
    hide(kp_rx_next);
    hide(kp_bit);
    hide(kp_pn);
    let b = d.skip(off as int);
    let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
    if let Ok((Some(p), _)) = u.0 {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, pn_offset, packet_end, .. }) => {
                let key = keys[space_idx(p.kind)]->Some_0.rx;
                assert(opens(d, off, key, largest[space_idx(p.kind)], p));
            },
            Some(SpecHeader::Short { dcid, pn_offset }) => {
                let lg = largest[2];
                let key = if kp is Some {
                    sel_keys(kp->Some_0, key_sel(kp->Some_0, kp_bit(b, pn_offset, kp->Some_0.cur.rx.hp), kp_pn(b, pn_offset, kp->Some_0.cur.rx.hp, lg)))
                } else {
                    keys[2]->Some_0.rx
                };
                assert(opens(d, off, key, lg, p));
            },
            _ => {},
        }
    }
}

proof fn lemma_walk_from(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    requires
        d.len() <= MAX_UDP_PAYLOAD,
    ensures
        forall|i: int| 0 <= i < open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).0.len() ==> opened_in(
            d,
            keys,
            kp,
            #[trigger] open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).0[i],
        ),
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(opened_in);
    let r0 = open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).0;
    if off < d.len() && !rx_over(kp, f) {
        lemma_unprotect_opened(d, off, keys, kp, f, largest, nn, now, pto);
        let u = rfc_unprotect_kp(d.skip(off as int), keys, kp, f, largest, nn, now, pto);
        if let Ok((p, n)) = u.0 {
            if n > 0 && off + n <= d.len() {
                let r = open_from_kp(d, off + n, keys, u.1, u.2, largest, nn, now, pto).0;
                if off + n < d.len() {
                    lemma_walk_from(d, off + n, keys, kp, u.2, largest, nn, now, pto);
                } else {
                    assert(r.len() == 0);
                }
                assert forall|i: int| 0 <= i < r0.len() implies opened_in(d, keys, kp, #[trigger] r0[i]) by {
                    if p is Some {
                        assert(r0 == seq![p->Some_0] + r);
                        if i > 0 {
                            assert(r0[i] == r[i - 1]);
                        }
                    }
                }
            }
        }
    }
}

/// Every packet the walk hands the connection is one of the datagram's under a key held.
pub proof fn lemma_walk_opened(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        forall|i: int| 0 <= i < rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets.len() ==> opened_in(
            d,
            keys,
            kp,
            #[trigger] rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).0.packets[i],
        ),
{
    if d.len() <= MAX_UDP_PAYLOAD {
        lemma_walk_from(d, 0, keys, kp, f, largest, nn, now, pto);
    }
}

} // verus!
