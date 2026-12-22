//! What routing reads of a header (RFC 9000 §5.2, §17.2, §17.3): its kind and where its DCID lies, with exactly
//! `rfc_header`'s acceptance, and without copying anything (`parse_header` copies an Initial's token, O(d)), so
//! `RouteApi::lookup` stays within its per-call constant.
use vstd::prelude::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vest_lib::core::spec::*;
#[allow(unused_imports)]
use wire::varint::*;

use crate::ack::varint_at;
use crate::cid::LOCAL_CID_LEN;
use crate::codes::*;
use crate::header::*;

verus! {

/// A header's kind.
pub enum Kind {
    Long(LongType),
    Short,
    Unsupported,
}

/// `k` and `dcid` are what `h` says.
pub open spec fn kind_of(k: Kind, h: Option<SpecHeader>, dcid: Seq<u8>) -> bool {
    match (k, h) {
        (Kind::Long(ty), Some(SpecHeader::Long { ty: t2, dcid: d2, .. })) => ty == t2 && d2 == dcid,
        (Kind::Short, Some(SpecHeader::Short { dcid: d2, .. })) => d2 == dcid,
        (Kind::Unsupported, Some(SpecHeader::UnsupportedVersion { .. })) => true,
        _ => false,
    }
}

/// What `classify` returns: `None` exactly when `rfc_header` drops `b`, else the kind and the DCID's place.
pub open spec fn classified(b: Seq<u8>, r: Option<(Kind, usize, usize)>) -> bool {
    match r {
        None => rfc_header(b, LOCAL_CID_LEN as nat) is None,
        Some((k, o, n)) => {
            &&& o + n <= b.len()
            &&& (k is Unsupported || n <= MAX_CID_LEN)
            &&& kind_of(k, rfc_header(b, LOCAL_CID_LEN as nat), b.subrange(o as int, o + n))
        },
    }
}

/// `classify`'s cost: the varints of the token's and the packet's lengths (nothing is copied).
pub open spec fn c_classify() -> nat {
    2 * c_varint()
}

fn classify_long(b: &[u8]) -> (r: (Option<(Kind, usize, usize)>, Ghost<nat>))
    requires
        b.len() > 0,
        b@[0] & 0x80u8 != 0,
    ensures
        classified(b@, r.0),
        r.1@ <= c_classify(),
{
    if b.len() < 6 {
        return (None, Ghost(0));
    }
    let version = ((b[1] as u32) << 24u32) | ((b[2] as u32) << 16u32) | ((b[3] as u32) << 8u32) | (b[4] as u32);
    let d = b[5] as usize;
    if b.len() < 7 + d {
        return (None, Ghost(0));
    }
    let s = b[6 + d] as usize;
    let p = 7 + d + s;
    if b.len() < p || version == 0 {
        return (None, Ghost(0));
    }
    if version != QUIC_V1 {
        return (Some((Kind::Unsupported, 6, d)), Ghost(0));
    }
    if b[0] & 0x40 == 0 || d > MAX_CID_LEN || s > MAX_CID_LEN {
        return (None, Ghost(0));
    }
    let t = (b[0] >> 4u8) & 3u8;
    let ty = if t == 0 {
        LongType::Initial
    } else if t == 1 {
        LongType::ZeroRtt
    } else if t == 2 {
        LongType::Handshake
    } else {
        return (None, Ghost(0));
    };
    let ghost sty = spec_long_type(b@[0]).unwrap();
    assert(ty == sty);
    let mut q = p;
    let ghost mut wt: nat = 0;
    if t == 0 {
        let (x, Ghost(w)) = varint_at(b, p);
        proof {
            wt = w;
        }
        match x {
            None => return (None, Ghost(wt)),
            Some((n, tl)) => {
                if tl > (b.len() - p - n) as u64 {
                    return (None, Ghost(wt));
                }
                q = p + n + tl as usize;
            },
        }
    }
    assert(rfc_token(b@, sty, p as int) is Some);
    assert(q == rfc_token(b@, sty, p as int).unwrap().1);
    let (x, Ghost(wl)) = varint_at(b, q);
    let r = match x {
        None => None,
        Some((m, len)) => {
            if len > (b.len() - q - m) as u64 {
                None
            } else {
                Some((Kind::Long(ty), 6, d))
            }
        },
    };
    (r, Ghost(wt + wl))
}

/// The header's kind and its DCID's offset and length.
pub fn classify(b: &[u8]) -> (r: (Option<(Kind, usize, usize)>, Ghost<nat>))
    ensures
        classified(b@, r.0),
        r.1@ <= c_classify(),
{
    if b.len() == 0 {
        (None, Ghost(0))
    } else if b[0] & 0x80 != 0 {
        classify_long(b)
    } else if b.len() < MIN_SHORT_PACKET || b[0] & 0x40 == 0 {
        (None, Ghost(0))
    } else {
        (Some((Kind::Short, 1, LOCAL_CID_LEN)), Ghost(0))
    }
}

} // verus!
