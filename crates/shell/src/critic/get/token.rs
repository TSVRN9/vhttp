//! The client's Initial after a Retry (RFC 9000 §8.1.2, §17.2.5.2): RFC 9001 A.2's packet, but to the Retry's ID, with its token, and padded
//! to 1200 bytes. It opens as said, so `retried::comes_back` can be met by a datagram that is on no premise but its bytes.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, retry_token};
#[cfg(verus_keep_ghost)]
use quic::datagram::*;
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_unprotect};
#[cfg(verus_keep_ghost)]
use quic::protect_token::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::bytes::*;
#[cfg(verus_keep_ghost)]
use crate::critic::hello::*;
#[cfg(verus_keep_ghost)]
use crate::critic::retried::*;
#[cfg(verus_keep_ghost)]
use crate::critic::retry_run::first_initial;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// The packet to `dcid`, unpadded.
pub open spec fn second_bare(ch: Seq<u8>, dcid: Seq<u8>) -> SpecOutPacket {
    SpecOutPacket { dcid, padding: 0, ..a_packet(ch) }
}

/// Padded to 1200 bytes with `tok` in it (RFC 9000 §14.1).
pub open spec fn second_packet(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>) -> SpecOutPacket {
    let q = second_bare(ch, dcid);
    SpecOutPacket { padding: (1200 - token_packet_len(q, tok)) as nat, ..q }
}

/// That packet, protected with `k`.
#[verifier::opaque]
pub open spec fn second_under(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>, k: SpecKeyPair) -> Seq<u8> {
    rfc_protect_token(second_packet(ch, dcid, tok), tok, k.rx)
}

/// The datagram: that packet under the Initial keys of the ID it is to (RFC 9001 §5.2).
pub open spec fn second_datagram(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>) -> Seq<u8> {
    second_under(ch, dcid, tok, rfc_initial_keys(dcid))
}

/// What the server makes of it.
#[verifier::opaque]
pub open spec fn second_plain(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>) -> SpecPlain {
    token_plain(second_packet(ch, dcid, tok), tok)
}

proof fn lemma_second_shape(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>)
    requires
        ch.len() == 241,
        dcid.len() == 8,
        tok.len() <= 100,
    ensures
        protect_ok(second_packet(ch, dcid, tok)),
        token_packet_len(second_packet(ch, dcid, tok), tok) == 1200,
{
    lemma_a_len(ch);
}

/// Its length and its header.
proof fn lemma_second_shown(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>, k: SpecKeyPair)
    requires
        ch.len() == 241,
        dcid.len() == 8,
        tok.len() <= 100,
    ensures
        second_under(ch, dcid, tok, k).len() == 1200,
        initial_of(second_under(ch, dcid, tok, k)) == Some((dcid, Seq::<u8>::empty(), tok)),
{
    hide(rfc_protect_token);
    hide(initial_of);
    reveal(second_under);
    lemma_second_shape(ch, dcid, tok);
    lemma_token_shown(second_packet(ch, dcid, tok), tok, k.rx);
}

/// With the keys that protected it it opens, whatever the other keys are.
proof fn lemma_second_unprotects(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>, k: SpecKeyPair, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>)
    requires
        ch.len() == 241,
        dcid.len() == 8,
        tok.len() <= 100,
        ks[0] == Some(k),
        low(lg, PacketKind::Initial),
    ensures
        rfc_unprotect(second_under(ch, dcid, tok, k), ks, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
            (Some(second_plain(ch, dcid, tok)), 1200),
        ),
{
    hide(rfc_protect_token);
    hide(rfc_unprotect);
    reveal(second_under);
    reveal(second_plain);
    lemma_second_shape(ch, dcid, tok);
    assert(vstd::arithmetic::power2::pow2(31) > 100) by {
        vstd::arithmetic::power2::lemma2_to64();
    }
    theorem_unprotect_token(second_packet(ch, dcid, tok), tok, k, ks, lg);
}

/// It is one packet, dropped without its keys.
proof fn lemma_second_holds(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>, k: SpecKeyPair)
    requires
        ch.len() == 241,
        dcid.len() == 8,
        tok.len() <= 100,
    ensures
        holds(second_under(ch, dcid, tok, k), k, false, second_plain(ch, dcid, tok)),
{
    hide(rfc_unprotect);
    hide(initial_of);
    let d = second_under(ch, dcid, tok, k);
    let p = second_plain(ch, dcid, tok);
    lemma_second_shown(ch, dcid, tok, k);
    assert(p.kind is Initial) by {
        reveal(second_plain);
    }
    assert forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && low(lg, PacketKind::Initial) && ks[0] == Some(k) implies #[trigger] rfc_unprotect(d, ks, lg) == Ok::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((Some(p), 1200)) by {
        lemma_second_unprotects(ch, dcid, tok, k, ks, lg);
    }
    let k0 = Seq::new(3, |i: int| Some(k));
    let l0 = Seq::new(3, |i: int| None::<u64>);
    lemma_second_unprotects(ch, dcid, tok, k, k0, l0);
    assert forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && low(lg, PacketKind::Initial) && ks[0] is None implies #[trigger] rfc_unprotect(d, ks, lg) == Ok::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((None, 1200)) by {
        lemma_keyless(d, k0, l0, ks, lg, p);
    }
    reveal(holds);
}

/// Under the keys of its ID it opens to that packet and its token.
pub proof fn lemma_second_opens(ch: Seq<u8>, dcid: Seq<u8>, tok: Seq<u8>)
    requires
        ch.len() == 241,
        dcid.len() == 8,
        tok.len() <= 100,
    ensures
        second_datagram(ch, dcid, tok).len() == 1200,
        initial_of(second_datagram(ch, dcid, tok)) == Some((dcid, Seq::<u8>::empty(), tok)),
        opens_to(second_datagram(ch, dcid, tok), dcid, second_plain(ch, dcid, tok), 1200),
{
    hide(rfc_unprotect);
    hide(initial_of);
    hide(rfc_initial_keys);
    let k = rfc_initial_keys(dcid);
    let d = second_datagram(ch, dcid, tok);
    let p = second_plain(ch, dcid, tok);
    lemma_second_shown(ch, dcid, tok, k);
    lemma_second_holds(ch, dcid, tok, k);
    assert(p.kind is Initial && p.pn < 10) by {
        reveal(second_plain);
    }
    assert forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && lg.len() == 3 && ks[0] == Some(k) && lg[0] is None implies #[trigger] rfc_unprotect(d, ks, lg) == Ok::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((Some(p), 1200)) by {
        lemma_second_unprotects(ch, dcid, tok, k, ks, lg);
    }
    reveal(opens_to);
}

/// The Retry's token, as the client has it.
pub open spec fn token_given(cfg: SpecConfig, read: u64, from: Addr, d: Seq<u8>) -> Seq<u8> {
    retry_token(cfg.retry_key, ends_at(read), from.b@, first_id(d))
}

/// The client's second datagram, after a Retry of `pool` sent at `read` for its first, `d`.
pub open spec fn answer_to(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, ch: Seq<u8>) -> Seq<u8> {
    second_datagram(ch, pool.subrange(0, 8), token_given(cfg, read, from, d))
}

/// What it opens to.
pub open spec fn answer_plain(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, ch: Seq<u8>) -> SpecPlain {
    second_plain(ch, pool.subrange(0, 8), token_given(cfg, read, from, d))
}

/// A client that is asked for its address comes back, if it does so before the token expires.
pub proof fn lemma_comes_back(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, read2: u64, ch: Seq<u8>)
    requires
        read2 < crate::io::CLOCK_END,
        pool.len() == crate::io::RAND_POOL,
        first_initial(d, pool),
        ch.len() == 241,
        read <= read2 < ends_at(read),
    ensures
        comes_back(cfg, read, pool, from, d, read2, answer_to(cfg, read, pool, from, d, ch), answer_plain(cfg, read, pool, from, d, ch)),
        answer_to(cfg, read, pool, from, d, ch).len() == 1200,
{
    hide(initial_of);
    let tok = token_given(cfg, read, from, d);
    crate::critic::retry_run::lemma_ids_short(d);
    crate::critic::retry_run::lemma_token_len(cfg.retry_key, ends_at(read), from.b@, first_id(d));
    lemma_second_opens(ch, pool.subrange(0, 8), tok);
    reveal(second_plain);
}

} // verus!
