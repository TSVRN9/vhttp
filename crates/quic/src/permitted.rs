//! A packet opened holds only frames that may come in a packet of its kind (RFC 9000 §12.4): any other is an error of the packet's.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead::*;
use crate::api_spec::opened::unprotected_at;
use crate::cid::LOCAL_CID_LEN;
use crate::codes::*;
use crate::conn::space_idx;
use crate::datagram::*;
use crate::frame::*;
use crate::header::*;
use crate::hp::*;
use crate::payload::*;
use crate::pn::*;
use crate::protect::*;
use crypto::aes::*;
use crypto::gcm::*;
use wire::varint::*;

verus! {

/// RESET_STREAM or STOP_SENDING.
pub open spec fn gives_up(f: SpecFrame) -> bool {
    f is ResetStream || f is StopSending
}

proof fn lemma_open_permitted(pkt: Seq<u8>, k: PacketKind, o: nat, key: SpecKeys, lg: Option<u64>)
    ensures
        rfc_open(pkt, k, o, key, lg) matches Some((_, Ok(fs))) ==> frames_received(fs, k),
{
    let u = rfc_hp_remove(pkt, o, rfc_hp_mask(key.hp, rfc_sample(pkt, o)));
    let n = spec_pn_len(u[0]) as nat;
    let e = (o + n) as int;
    let pn = rfc_decode_pn(lg, be_val(u.subrange(o as int, e)) as u64, 8 * n) as u64;
    if let Some(pt) = spec_gcm_open(key.key, rfc_nonce(key.iv, pn), u.take(e), u.subrange(e, pkt.len() as int)) {
        theorem_payload_received_wf(pt, k);
    }
}

/// The packet's kind is the key's, and its frames are that kind's.
#[verifier::spinoff_prover]
pub proof fn lemma_unprotected_permitted(d: Seq<u8>, off: nat, k: PacketKind, key: SpecKeyPair, lg: Option<u64>)
    ensures
        unprotected_at(d, off, k, key, lg) matches Ok((Some(p), _)) ==> frames_received(p.frames, p.kind),
{
    hide(rfc_open);
    let b = d.skip(off as int);
    if b.len() <= MAX_UDP_PAYLOAD {
        match rfc_header(b, LOCAL_CID_LEN as nat) {
            Some(SpecHeader::Long { ty, pn_offset, packet_end, .. }) => {
                let kind = if ty is Initial { PacketKind::Initial } else { PacketKind::Handshake };
                lemma_open_permitted(b.take(packet_end as int), kind, pn_offset, key.rx, lg);
            },
            Some(SpecHeader::Short { pn_offset, .. }) => {
                lemma_open_permitted(b, PacketKind::OneRtt, pn_offset, key.rx, lg);
            },
            _ => {},
        }
    }
}

/// A packet that is no 1-RTT packet gives no stream up.
pub proof fn lemma_early_keeps(fs: Seq<SpecFrame>, k: PacketKind)
    requires
        frames_received(fs, k),
        !(k is OneRtt),
    ensures
        forall|i: int| 0 <= i < fs.len() ==> !gives_up(#[trigger] fs[i]),
{
    assert forall|i: int| 0 <= i < fs.len() implies !gives_up(#[trigger] fs[i]) by {
        assert(frame_permitted(spec_frame_type(fs[i]), k));
    }
}

} // verus!
