//! What a datagram that holds one packet of the client's is to the server: `holds`, opaque, so that no lemma over the history ever
//! opens the cipher.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::kp_bit;
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::datagram::{out_packet_len, SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::payload::{non_padding, PacketKind};
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect_g, rfc_unprotect, theorem_unprotect_protect_g};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// The largest packet numbers `lg` are small, or none came yet.
pub open spec fn low(lg: Seq<Option<u64>>, k: PacketKind) -> bool {
    lg.len() == 3 && (lg[space_idx(k)] matches Some(n) ==> n < 10)
}

/// `d` is one packet: with the client's keys `key` it opens to `p`, and with no key of its kind it is dropped. `kp` is a 1-RTT
/// packet's Key Phase bit.
#[verifier::opaque]
pub open spec fn holds(d: Seq<u8>, key: SpecKeyPair, kp: bool, p: SpecPlain) -> bool {
    &&& d.len() > 0
    &&& forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && low(lg, p.kind) ==> match ks[space_idx(p.kind)] {
            Some(x) => x == key ==> #[trigger] rfc_unprotect(d, ks, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), d.len())),
            None => rfc_unprotect(d, ks, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((None, d.len())),
        }
    &&& p.kind is OneRtt ==> kp_bit(d, 1 + LOCAL_CID_LEN as nat, key.rx.hp) == kp
}

/// Its header.
pub open spec fn headed(d: Seq<u8>, p: SpecPlain) -> bool {
    &&& dcid_of(d) == Some(p.dcid)
    &&& packet_after(d, 0) == d.len()
    &&& !(rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. }))
}

proof fn lemma_headed(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>, p: SpecPlain)
    requires
        rfc_unprotect(d, ks, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), d.len())),
        d.len() > 0,
    ensures
        headed(d, p),
{
    assert(d.skip(0) =~= d);
}

/// Without the key of its kind it is dropped.
pub proof fn lemma_keyless(d: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>, kn: Seq<Option<SpecKeyPair>>, ln: Seq<Option<u64>>, p: SpecPlain)
    requires
        rfc_unprotect(d, ks, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), d.len())),
        kn[space_idx(p.kind)] is None,
    ensures
        rfc_unprotect(d, kn, ln) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((None, d.len())),
{
}

pub proof fn lemma_unpadded_two(fs: Seq<SpecFrame>)
    requires
        fs.len() == 2,
        !(fs[0] is Padding) && !(fs[1] is Padding),
    ensures
        non_padding(fs) == fs,
{
    let f1 = fs.skip(1);
    assert(f1.skip(1) =~= Seq::<SpecFrame>::empty());
    assert(non_padding(f1.skip(1)) =~= Seq::<SpecFrame>::empty());
    assert(non_padding(f1) =~= f1);
    assert(non_padding(fs) =~= fs);
}

pub proof fn lemma_unpadded_three(fs: Seq<SpecFrame>)
    requires
        fs.len() == 3,
        !(fs[0] is Padding) && !(fs[1] is Padding) && !(fs[2] is Padding),
    ensures
        non_padding(fs) == fs,
{
    lemma_unpadded_two(fs.skip(1));
    assert(non_padding(fs) =~= fs);
}

/// A packet the client protected is `p` to us.
pub proof fn lemma_holds_one(q: SpecOutPacket, key: SpecKeyPair, kp: bool, p: SpecPlain)
    requires
        protect_ok(q),
        q.pn < 10 && q.pn_len == 4,
        forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is HandshakeDone),
        p == (SpecPlain { kind: q.kind, dcid: q.dcid, scid: q.scid, token: Seq::empty(), pn: q.pn, frames: quic::payload::non_padding(q.frames) }),
        q.kind is OneRtt ==> q.dcid.len() == LOCAL_CID_LEN,
        out_packet_len(q) <= 1200,
    ensures
        holds(rfc_protect_g(q, key.rx, kp), key, kp, p),
        rfc_protect_g(q, key.rx, kp).len() == out_packet_len(q),
{
    let d = rfc_protect_g(q, key.rx, kp);
    quic::protect::lemma_rfc_protect_g_len(q, key.rx, kp);
    assert(pow2(31) > 100) by {
        vstd::arithmetic::power2::lemma2_to64();
    }
    assert(d + Seq::<u8>::empty() =~= d);
    assert forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && low(lg, p.kind) && ks[space_idx(p.kind)] == Some(key) implies #[trigger] rfc_unprotect(d, ks, lg) == Ok::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((Some(p), d.len())) by {
        theorem_unprotect_protect_g(q, key, kp, ks, lg, Seq::empty());
    }
    let k0 = Seq::new(3, |i: int| Some(key));
    let l0 = Seq::new(3, |i: int| None::<u64>);
    assert forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && low(lg, p.kind) && ks[space_idx(p.kind)] is None implies #[trigger] rfc_unprotect(d, ks, lg) == Ok::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((None, d.len())) by {
        assert(rfc_unprotect(d, k0, l0) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), d.len())));
        lemma_keyless(d, k0, l0, ks, lg, p);
    }
    if q.kind is OneRtt {
        quic::api_spec::conn_vocab::critic::lemma_phase_kept(q, key.rx, kp);
    }
    reveal(holds);
}

/// A packet the client protected is that to us.
pub proof fn lemma_holds(q: SpecOutPacket, key: SpecKeyPair, kp: bool)
    requires
        protect_ok(q),
        q.pn < 10 && q.pn_len == 4,
        2 <= q.frames.len() <= 3,
        forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is Padding) && !(q.frames[i] is HandshakeDone),
        q.kind is OneRtt ==> q.dcid.len() == LOCAL_CID_LEN,
        out_packet_len(q) <= 1200,
    ensures
        holds(rfc_protect_g(q, key.rx, kp), key, kp, crate::critic::get::run::plain(q)),
        rfc_protect_g(q, key.rx, kp).len() == out_packet_len(q),
{
    if q.frames.len() == 2 {
        lemma_unpadded_two(q.frames);
    } else {
        lemma_unpadded_three(q.frames);
    }
    lemma_holds_one(q, key, kp, crate::critic::get::run::plain(q));
}

pub proof fn lemma_holds_header(d: Seq<u8>, key: SpecKeyPair, kp: bool, p: SpecPlain)
    requires
        holds(d, key, kp, p),
    ensures
        headed(d, p),
        d.len() > 0,
{
    reveal(holds);
    let k0 = Seq::new(3, |i: int| Some(key));
    let l0 = Seq::new(3, |i: int| None::<u64>);
    assert(low(l0, p.kind) && k0[space_idx(p.kind)] == Some(key));
    assert(rfc_unprotect(d, k0, l0) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), d.len())));
    lemma_headed(d, k0, l0, p);
}

/// `kp_bit`, opaque: opened, it brings the cipher in.
#[verifier::opaque]
pub open spec fn phase_bit(d: Seq<u8>, hp: Seq<u8>) -> bool {
    kp_bit(d, 1 + LOCAL_CID_LEN as nat, hp)
}

pub proof fn lemma_bit_is(d: Seq<u8>, key: SpecKeyPair, kp: bool, p: SpecPlain)
    requires
        holds(d, key, kp, p),
        p.kind is OneRtt,
    ensures
        phase_bit(d, key.rx.hp) == kp,
{
    reveal(holds);
    reveal(phase_bit);
}

/// The datagram has one packet, at its start.
pub proof fn lemma_one_packet(d: Seq<u8>, off: nat)
    requires
        packet_after(d, 0) == d.len(),
        d.len() > 0,
        packet_at(d, off),
    ensures
        off == 0,
{
    let n = choose|n: nat| #[trigger] nth_off(d, n) == off;
    lemma_nth(d, n);
}

proof fn lemma_nth(d: Seq<u8>, n: nat)
    requires
        packet_after(d, 0) == d.len(),
        d.len() > 0,
    ensures
        n == 0 ==> nth_off(d, n) == 0,
        n > 0 ==> nth_off(d, n) >= d.len(),
    decreases n,
{
    if n > 0 {
        lemma_nth(d, (n - 1) as nat);
    }
}

} // verus!
