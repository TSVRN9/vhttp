//! A unidirectional stream in error, as its bytes go on and more streams are seen: once its bytes hold an error, no more bytes, no end and
//! no other stream take it away (RFC 9114 §6.2, §7; RFC 9204 §4.2). The code may change: a stream that turns out to be the second of its
//! type has that error. Request streams: `h3_req_ends`. Spec and proof only.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::frame::*;
#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use crate::qpack::instructions::{lemma_decoder_stream_err, lemma_encoder_stream_err};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::qpack::instructions::{rfc_decoder_stream, rfc_encoder_stream};
#[allow(unused_imports)]
use crate::uni::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use wire::varint::rfc_varint_decode;
#[cfg(verus_keep_ghost)]  // a proof fn: erased in a plain build
use wire::varint::{lemma_decode_len_bounds, lemma_decode_prefix};

verus! {

/// Every critical stream of `a` is one of `b`.
pub open spec fn seen_in(a: SeenUni, b: SeenUni) -> bool {
    &&& a.control ==> b.control
    &&& a.encoder ==> b.encoder
    &&& a.decoder ==> b.decoder
}

/// The type of a stream, once its bytes give one, is the type of all of them.
pub proof fn lemma_type_on(b: Seq<u8>, d: Seq<u8>)
    requires
        rfc_varint_decode(b) is Some,
    ensures
        rfc_varint_decode(b + d) == rfc_varint_decode(b),
        (b + d).skip((rfc_varint_decode(b)->0).0 as int) =~= b.skip((rfc_varint_decode(b)->0).0 as int) + d,
{
    lemma_decode_prefix(b, d);
    lemma_decode_len_bounds(b);
}

proof fn lemma_control_on(b: Seq<u8>, d: Seq<u8>, st: CtrlState, fin: bool)
    requires
        rfc_control(b, st, false).1 is Some,
    ensures
        rfc_control(b + d, st, fin).1 == rfc_control(b, st, false).1,
    decreases b.len(),
{
    hide(rfc_frame_payload);
    hide(rfc_control_frame);
    hide(rfc_control_header_error);
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        lemma_frame_header_prefix(b, d);
        if rfc_control_header_error(st, ty, len) is None {
            assert(b.len() >= h + len);
            assert((b + d).subrange(h as int, h + len) =~= b.subrange(h as int, h + len));
            assert((b + d).skip(h + len) =~= b.skip(h + len) + d);
            if let Ok(f) = rfc_frame_payload(ty, b.subrange(h as int, h + len)) {
                if let Ok((evs, st2)) = rfc_control_frame(st, f) {
                    lemma_control_on(b.skip(h + len), d, st2, fin);
                }
            }
        }
    }
}

/// More streams seen take no error away.
pub proof fn lemma_uni_seen(b: Seq<u8>, fin: bool, s1: SeenUni, s2: SeenUni)
    requires
        rfc_uni_stream(b, fin, s1).1 is Some,
        seen_in(s1, s2),
    ensures
        rfc_uni_stream(b, fin, s2).1 is Some,
{
    hide(rfc_tail);
}

/// An error in the first bytes of a stream, not all of it, is one in all of them.
pub proof fn lemma_uni_on(b: Seq<u8>, d: Seq<u8>, fin: bool, s1: SeenUni, s2: SeenUni)
    requires
        rfc_uni_stream(b, false, s1).1 is Some,
        seen_in(s1, s2),
    ensures
        rfc_uni_stream(b + d, fin, s2).1 is Some,
{
    hide(rfc_control);
    hide(rfc_encoder_stream);
    hide(rfc_decoder_stream);
    let (n, ty) = rfc_varint_decode(b)->0;
    lemma_type_on(b, d);
    if !(ty == STREAM_PUSH || rfc_duplicate(s2, ty)) {
        let r = b.skip(n as int);
        match rfc_kind_of(ty) {
            UniKind::Control => {
                lemma_control_on(r, d, ctrl_init(), fin);
            },
            UniKind::QpackEncoder => {
                lemma_encoder_stream_err(r, d);
            },
            UniKind::QpackDecoder => {
                lemma_decoder_stream_err(r, d);
            },
            _ => {},
        }
    }
}

} // verus!
