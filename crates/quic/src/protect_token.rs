//! A client's Initial with a token (RFC 9000 §17.2.2), and that `rfc_unprotect` reads it back: the packet a client sends after a
//! Retry (§8.1.2). A server sends no token (§17.2.2: "a server MUST set the Token Length field to 0"), so `protect` writes none and
//! this is a spec alone: the shell's critic builds its accepted history after a Retry from it. Proofs only.
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use wire::varint::*;

use crate::aead::*;
use crate::cid::LOCAL_CID_LEN;
#[allow(unused_imports)]
use crate::codes::*;
use crate::datagram::*;
use crate::frame::*;
use crate::header::*;
use crate::hp::*;
use crate::payload::*;
use crate::pn::*;
use crate::protect::*;
#[allow(unused_imports)]
use crypto::aes::*;
#[allow(unused_imports)]
use crypto::gcm::*;

verus! {

/// Token Length and Token (RFC 9000 §17.2.2).
pub open spec fn token_field(tok: Seq<u8>) -> Seq<u8> {
    spec_varint(tok.len() as u64) + tok
}

/// The Initial's header with token `tok`: `spec_header_bytes` where `tok` is empty.
pub open spec fn token_header(p: SpecOutPacket, tok: Seq<u8>) -> Seq<u8> {
    spec_long_head(LongType::Initial, p.dcid, p.scid, p.pn_len) + token_field(tok) + spec_varint(length_field(p) as u64) + pn_be(p.pn, p.pn_len as nat)
}

/// The packet before header protection.
pub open spec fn token_sealed(p: SpecOutPacket, tok: Seq<u8>, k: SpecKeys) -> Seq<u8> {
    let h = token_header(p, tok);
    h + spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p))
}

/// `rfc_protect` with a token.
pub open spec fn rfc_protect_token(p: SpecOutPacket, tok: Seq<u8>, k: SpecKeys) -> Seq<u8> {
    let w = token_sealed(p, tok, k);
    let o = (token_header(p, tok).len() - p.pn_len) as nat;
    rfc_hp_apply(w, o, rfc_hp_mask(k.hp, rfc_sample(w, o)))
}

/// Its length.
pub open spec fn token_packet_len(p: SpecOutPacket, tok: Seq<u8>) -> nat {
    7 + p.dcid.len() + p.scid.len() + rfc_varint_min_len(tok.len() as u64) + tok.len() + rfc_varint_min_len(length_field(p) as u64) + length_field(p)
}

/// What the server makes of it.
pub open spec fn token_plain(p: SpecOutPacket, tok: Seq<u8>) -> SpecPlain {
    SpecPlain { kind: p.kind, dcid: p.dcid, scid: p.scid, token: tok, pn: p.pn, frames: non_padding(p.frames) }
}

/// `spec_header_bytes` is the header of no token.
pub proof fn lemma_no_token(p: SpecOutPacket, k: SpecKeys)
    requires
        p.kind is Initial,
        protect_ok(p),
    ensures
        rfc_protect_token(p, Seq::empty(), k) == rfc_protect(p, k),
{
    lemma_one_zero();
    assert(token_field(Seq::empty()) =~= seq![0u8]);
    assert(p.pn_len + (plaintext_len(p) + AEAD_TAG_LEN) == length_field(p));
}

proof fn lemma_one_zero()
    ensures
        spec_varint(0) =~= seq![0u8],
{
    theorem_serialize_matches_rfc(0);
    lemma_serialize_bytes::<true>(0);
    assert(spec_varint(0).len() == 1);
    let b = spec_varint(0)[0];
    assert(b & 0x3fu8 == 0 && b >> 6u8 == 0 ==> b == 0) by (bit_vector);
}

/// The header's parts: its length, its first byte and the packet number at its end.
proof fn lemma_token_header(p: SpecOutPacket, tok: Seq<u8>)
    requires
        protect_ok(p),
        p.kind is Initial,
        tok.len() < 16384,
    ensures
        ({
            let h = token_header(p, tok);
            &&& h.len() + plaintext_len(p) + AEAD_TAG_LEN == token_packet_len(p, tok)
            &&& h.len() >= p.pn_len + 1
            &&& h[0] == spec_long_first_byte(LongType::Initial, p.pn_len)
            &&& h[0] & 0x80u8 == 0x80u8
            &&& spec_pn_len(h[0]) == p.pn_len
            &&& spec_reserved_bits_zero(h[0], true)
            &&& h.subrange(h.len() - p.pn_len, h.len() as int) == pn_be(p.pn, p.pn_len as nat)
        }),
{
    hide(pn_be);
    hide(spec_varint);
    let h = token_header(p, tok);
    let c = pn_be(p.pn, p.pn_len as nat);
    let a = spec_long_head(LongType::Initial, p.dcid, p.scid, p.pn_len) + token_field(tok) + spec_varint(length_field(p) as u64);
    lemma_pn_roundtrip(p.pn, p.pn_len as nat);
    lemma_tail(a, c);
    lemma_varint_len(tok.len() as u64);
    lemma_varint_len(length_field(p) as u64);
    bv_long_first_byte(long_type_code(LongType::Initial), (p.pn_len - 1) as u8);
    let b0 = h[0];
    assert(b0 & 0x80u8 == 0x80u8) by (bit_vector)
        requires
            b0 & 0x80u8 != 0,
    ;
}

proof fn lemma_varint_len(v: u64)
    requires
        v < 16384,
    ensures
        spec_varint(v).len() == rfc_varint_min_len(v),
        rfc_varint_decode(spec_varint(v)) == Some((rfc_varint_min_len(v), v)),
        rfc_varint_min_len(v) == if v < 64 { 1nat } else { 2nat },
{
    theorem_serialize_matches_rfc(v);
}

/// A varint and what it counts, read where they were written.
proof fn lemma_read_at(b: Seq<u8>, p: int, v: u64, after: Seq<u8>)
    requires
        0 <= p <= b.len(),
        v < 16384,
        b.skip(p) == spec_varint(v) + after,
    ensures
        rfc_varint_decode(b.skip(p)) == Some((spec_varint(v).len(), v)),
        b.skip(p + spec_varint(v).len()) == after,
        p + spec_varint(v).len() + after.len() == b.len(),
{
    let e = spec_varint(v);
    lemma_varint_len(v);
    lemma_decode_prefix(e, after);
    assert(e.add(after) == b.skip(p));
    assert(b.skip(p).len() == b.len() - p);
    assert forall|i: int| 0 <= i < after.len() implies #[trigger] b.skip(p + e.len())[i] == after[i] by {
        assert(b.skip(p)[e.len() + i] == after[i]);
    }
    assert(b.skip(p + e.len()) =~= after);
}

/// The header reads back, before protection: `after` is all that follows the Length field.
#[verifier::spinoff_prover]
proof fn lemma_token_parse(dcid: Seq<u8>, scid: Seq<u8>, pn_len: u8, tok: Seq<u8>, l: u64, after: Seq<u8>)
    requires
        dcid.len() <= MAX_CID_LEN,
        scid.len() <= MAX_CID_LEN,
        1 <= pn_len <= 4,
        tok.len() < 16384,
        l < 16384,
        l == after.len(),
    ensures
        ({
            let b = spec_long_head(LongType::Initial, dcid, scid, pn_len) + (token_field(tok) + (spec_varint(l) + after));
            let q = 7 + dcid.len() + scid.len() + token_field(tok).len() + spec_varint(l).len();
            rfc_long_header(b) == Some(SpecHeader::Long { ty: LongType::Initial, dcid, scid, token: tok, pn_offset: q, packet_end: b.len() })
        }),
{
    hide(spec_varint);
    hide(spec_long_head);
    hide(rfc_varint_decode);
    let rest = spec_varint(l) + after;
    let tail = token_field(tok) + rest;
    let b = spec_long_head(LongType::Initial, dcid, scid, pn_len) + tail;
    let p = 7 + dcid.len() + scid.len();
    lemma_long_head(LongType::Initial, dcid, scid, pn_len, tail);
    bv_long_first_byte(long_type_code(LongType::Initial), (pn_len - 1) as u8);
    assert(b.skip(p as int) =~= spec_varint(tok.len() as u64) + (tok + rest));
    lemma_read_at(b, p as int, tok.len() as u64, tok + rest);
    let t = p + spec_varint(tok.len() as u64).len();
    assert(b.subrange(t as int, (t + tok.len()) as int) =~= b.skip(t as int).subrange(0, tok.len() as int));
    assert((tok + rest).subrange(0, tok.len() as int) =~= tok);
    let q = t + tok.len();
    assert(b.skip(q as int) =~= b.skip(t as int).skip(tok.len() as int));
    assert((tok + rest).skip(tok.len() as int) =~= rest);
    lemma_read_at(b, q as int, l, after);
}

/// The packet: its length, and what header protection leaves alone.
#[verifier::spinoff_prover]
proof fn lemma_token_shape(p: SpecOutPacket, tok: Seq<u8>, k: SpecKeys)
    requires
        protect_ok(p),
        p.kind is Initial,
        tok.len() < 16384,
    ensures
        ({
            let w = token_sealed(p, tok, k);
            let o = (token_header(p, tok).len() - p.pn_len) as nat;
            let d = rfc_protect_token(p, tok, k);
            &&& w.len() == token_packet_len(p, tok)
            &&& d.len() == w.len()
            &&& 1 <= o && o + 20 <= w.len()
            &&& rfc_hp_mask(k.hp, rfc_sample(w, o)).len() == 5
            &&& rfc_sample(d, o) == rfc_sample(w, o)
            &&& d.subrange(1, o as int) == w.subrange(1, o as int)
            &&& w[0] & 0x80u8 == 0x80u8
            &&& d[0] & 0xf0u8 == w[0] & 0xf0u8
        }),
{
    hide(spec_gcm_seal);
    hide(rfc_hp_mask);
    hide(rfc_hp_apply);
    hide(rfc_sample);
    hide(rfc_nonce);
    hide(token_header);
    hide(spec_plaintext);
    let h = token_header(p, tok);
    let o = (h.len() - p.pn_len) as nat;
    let w = token_sealed(p, tok, k);
    let mask = rfc_hp_mask(k.hp, rfc_sample(w, o));
    lemma_token_header(p, tok);
    assert(spec_plaintext(p).len() == plaintext_len(p)) by {
        reveal(spec_plaintext);
    }
    lemma_gcm_open_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    lemma_mask_len(k.hp, rfc_sample(w, o));
    lemma_hp_frame(w, o, mask);
    assert(w[0] == h[0]);
}

/// Its header, read before any key.
#[verifier::spinoff_prover]
proof fn lemma_token_read(p: SpecOutPacket, tok: Seq<u8>, k: SpecKeys)
    requires
        protect_ok(p),
        p.kind is Initial,
        tok.len() < 16384,
    ensures
        ({
            let d = rfc_protect_token(p, tok, k);
            let o = (token_header(p, tok).len() - p.pn_len) as nat;
            &&& rfc_long_header(d) == Some(
                SpecHeader::Long { ty: LongType::Initial, dcid: p.dcid, scid: p.scid, token: tok, pn_offset: o, packet_end: token_packet_len(p, tok) },
            )
            &&& rfc_header(d, LOCAL_CID_LEN as nat) == rfc_long_header(d)
        }),
{
    hide(spec_gcm_seal);
    hide(spec_varint);
    hide(rfc_long_header);
    hide(rfc_hp_mask);
    hide(rfc_hp_apply);
    hide(rfc_sample);
    hide(rfc_nonce);
    hide(rfc_protect_token);
    hide(spec_plaintext);
    let o = (token_header(p, tok).len() - p.pn_len) as nat;
    let c = spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), token_header(p, tok), spec_plaintext(p));
    let w = token_sealed(p, tok, k);
    let d = rfc_protect_token(p, tok, k);
    let l = length_field(p) as u64;
    let after = pn_be(p.pn, p.pn_len as nat) + c;
    lemma_token_shape(p, tok, k);
    lemma_token_header(p, tok);
    lemma_pn_roundtrip(p.pn, p.pn_len as nat);
    assert(w =~= spec_long_head(LongType::Initial, p.dcid, p.scid, p.pn_len) + (token_field(tok) + (spec_varint(l) + after)));
    lemma_token_parse(p.dcid, p.scid, p.pn_len, tok, l, after);
    let (a0, w0) = (d[0], w[0]);
    assert(a0 & 0x80u8 != 0 && w0 & 0x80u8 != 0) by (bit_vector)
        requires
            a0 & 0xf0u8 == w0 & 0xf0u8,
            w0 & 0x80u8 == 0x80u8,
    ;
    lemma_header_long(w);
    lemma_header_long(d);
    lemma_header_frame(d, w, o);
}

/// With the same keys, the packet number and the frames come back.
#[verifier::spinoff_prover]
proof fn lemma_token_opens(p: SpecOutPacket, tok: Seq<u8>, k: SpecKeys, largest: Option<u64>)
    requires
        protect_ok(p),
        p.kind is Initial,
        tok.len() < 16384,
        forall|i: int| 0 <= i < p.frames.len() ==> !(#[trigger] p.frames[i] is HandshakeDone),
        expected_pn(largest) - pow2((8 * p.pn_len - 1) as nat) < p.pn <= expected_pn(largest) + pow2((8 * p.pn_len - 1) as nat),
    ensures
        rfc_open(rfc_protect_token(p, tok, k), p.kind, (token_header(p, tok).len() - p.pn_len) as nat, k, largest) == Some(
            (p.pn, Ok::<Seq<SpecFrame>, u64>(non_padding(p.frames))),
        ),
{
    hide(spec_gcm_seal);
    hide(spec_gcm_open);
    hide(rfc_payload);
    hide(rfc_hp_remove);
    hide(rfc_hp_apply);
    hide(rfc_decode_pn);
    hide(pn_be);
    hide(be_val);
    hide(token_header);
    hide(rfc_hp_mask);
    hide(rfc_sample);
    hide(rfc_nonce);
    hide(spec_plaintext);
    let h = token_header(p, tok);
    let n = p.pn_len;
    let o = (h.len() - n) as nat;
    let c = spec_gcm_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    let w = token_sealed(p, tok, k);
    lemma_token_shape(p, tok, k);
    lemma_token_header(p, tok);
    lemma_hp_roundtrip(w, o, rfc_hp_mask(k.hp, rfc_sample(w, o)));
    lemma_pn_roundtrip(p.pn, n as nat);
    assert(w[0] == h[0]);
    assert(w.subrange(o as int, o + n) =~= h.subrange(o as int, h.len() as int));
    theorem_decode_pn_recovers(p.pn, largest, n);
    lemma_gcm_open_seal(k.key, rfc_nonce(k.iv, p.pn), h, spec_plaintext(p));
    assert(w.take(o + n) =~= h);
    assert(w.subrange(o + n, w.len() as int) =~= c);
    theorem_payload_padded(p.frames, p.padding, p.kind);
    assert(spec_plaintext(p) == spec_frames_bytes(p.frames) + Seq::new(p.padding, |i: int| 0u8)) by {
        reveal(spec_plaintext);
    }
}

/// `theorem_unprotect_protect` for an Initial with a token: the server reads the packet back, its token with it.
#[verifier::spinoff_prover]
pub proof fn theorem_unprotect_token(p: SpecOutPacket, tok: Seq<u8>, k: SpecKeyPair, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>)
    requires
        protect_ok(p),
        p.kind is Initial,
        tok.len() < 16384,
        keys[0] == Some(k),
        forall|i: int| 0 <= i < p.frames.len() ==> !(#[trigger] p.frames[i] is HandshakeDone),
        largest[0] matches Some(l) ==> l < PN_MAX,
        expected_pn(largest[0]) - pow2((8 * p.pn_len - 1) as nat) < p.pn <= expected_pn(largest[0]) + pow2((8 * p.pn_len - 1) as nat),
        token_packet_len(p, tok) <= MAX_UDP_PAYLOAD,
    ensures
        rfc_unprotect(rfc_protect_token(p, tok, k.rx), keys, largest) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
            (Some(token_plain(p, tok)), token_packet_len(p, tok)),
        ),
{
    hide(rfc_open);
    hide(rfc_protect_token);
    hide(rfc_header);
    hide(rfc_long_header);
    hide(token_header);
    hide(token_sealed);
    let d = rfc_protect_token(p, tok, k.rx);
    lemma_token_shape(p, tok, k.rx);
    lemma_token_read(p, tok, k.rx);
    lemma_token_opens(p, tok, k.rx, largest[0]);
    assert(d.take(d.len() as int) =~= d);
}

/// What a server reads of it before it has keys (`p10a::initial_of`), and its length.
pub proof fn lemma_token_shown(p: SpecOutPacket, tok: Seq<u8>, k: SpecKeys)
    requires
        protect_ok(p),
        p.kind is Initial,
        tok.len() < 16384,
    ensures
        crate::api_spec::p10a::initial_of(rfc_protect_token(p, tok, k)) == Some((p.dcid, p.scid, tok)),
        rfc_protect_token(p, tok, k).len() == token_packet_len(p, tok),
{
    hide(rfc_protect_token);
    hide(rfc_long_header);
    lemma_token_shape(p, tok, k);
    lemma_token_read(p, tok, k);
}

} // verus!
