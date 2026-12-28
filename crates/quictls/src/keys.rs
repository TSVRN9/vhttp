//! QUIC Initial secrets and packet keys (RFC 9001 §5.1, §5.2), for any destination connection ID.
use tls::hkdf_label::*;
use tls::label_block::*;
use byteq::wipe::*;
use crypto::hkdf::*;
use quic::aead::*;
use vstd::prelude::*;
use byteq::budget::Room;
use byteq::budget::{tick, Budget};
use byteq::wipe::*;

verus! {

// QUIC Initial secrets and packet keys (RFC 9001 §5.1, §5.2)
pub const LABEL_CLIENT_IN: [u8; 9] = *b"client in";
pub const LABEL_SERVER_IN: [u8; 9] = *b"server in";
pub const LABEL_QUIC_KEY: [u8; 8] = *b"quic key";
pub const LABEL_QUIC_IV: [u8; 7] = *b"quic iv";
pub const LABEL_QUIC_HP: [u8; 7] = *b"quic hp";
// RFC 9001 §6.1: the next generation of secrets
pub const LABEL_QUIC_KU: [u8; 7] = *b"quic ku";

// RFC 9001 §5.2: initial_salt = 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a
pub const INITIAL_SALT: [u8; 20] = [
    0x38, 0x76, 0x2c, 0xf7, 0xf5, 0x59, 0x34, 0xb3, 0x4d, 0x17,
    0x9a, 0xe6, 0xa4, 0xc8, 0x0c, 0xad, 0xcc, 0xbb, 0x7f, 0x0a,
];

/// initial_secret = HKDF-Extract(initial_salt, client_dst_connection_id).
pub open spec fn rfc_initial_secret(dcid: Seq<u8>) -> Seq<u8> {
    spec_hkdf_extract(INITIAL_SALT@, dcid)
}

/// RFC 9001 §5.1: key, iv and hp from a traffic secret (AES-128-GCM sizes).
pub open spec fn rfc_packet_keys(secret: Seq<u8>) -> SpecKeys {
    SpecKeys {
        key: spec_hkdf_expand_label(secret, LABEL_QUIC_KEY@, seq![], 16),
        iv: spec_hkdf_expand_label(secret, LABEL_QUIC_IV@, seq![], 12),
        hp: spec_hkdf_expand_label(secret, LABEL_QUIC_HP@, seq![], 16),
    }
}

/// The server's view of the Initial keys: it receives under the client's secret and sends under
/// its own.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.2
//# The HKDF-Expand-Label function defined in TLS 1.3 MUST be used for
//# Initial packets even where the TLS versions offered do not include
//# TLS 1.3.
pub open spec fn rfc_initial_keys(dcid: Seq<u8>) -> SpecKeyPair {
    let init = rfc_initial_secret(dcid);
    SpecKeyPair {
        rx: rfc_packet_keys(spec_hkdf_expand_label(init, LABEL_CLIENT_IN@, seq![], 32)),
        tx: rfc_packet_keys(spec_hkdf_expand_label(init, LABEL_SERVER_IN@, seq![], 32)),
    }
}

/// `label_1`'s work and one block's copy and wipe, within what `c_expand_label` charges for a label of `ll` octets.
proof fn lemma_expand_work(ll: nat, len: nat)
    requires
        1 <= len <= 32,
    ensures
        c_label_1() + len + 32 <= c_expand_label(ll, 0, len) + len,
{
    assert((len + 31) / 32 == 1);
    assert(1 * (3 * (10 + ll) + 1000) == 3 * (10 + ll) + 1000);
}

#[ct::secret(secret)] #[ct::public(label)]
fn expand_16(secret: &[u8; 32], label: &[u8]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        label_ok(label@),
        label@.len() <= 44,
    ensures
        r.0@ == spec_hkdf_expand_label(secret@, label@, seq![], 16),
        r.1@ <= c_expand_label(label@.len(), 0, 16) + 16,
{
    hide(c_expand_label);
    hide(c_label_1);
    proof {
        lemma_expand_work(label@.len() as nat, 16);
    }
    let (mut v, Ghost(we)) = label_1(secret, label, 16);
    assert(seq![] =~= Seq::<u8>::empty());
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> r@[j] == v@[j],
        decreases 16 - i,
    {
        r[i] = v[i];
        i += 1;
    }
    assert(r@ =~= v@.take(16));
    wipe32(&mut v);
    assert(v@ == zeroed(32));
    (r, Ghost(we + 16 + 32))
}

#[ct::secret(secret)] #[ct::public(label)]
fn expand_12(secret: &[u8; 32], label: &[u8]) -> (r: ([u8; 12], Ghost<nat>))
    requires
        label_ok(label@),
        label@.len() <= 44,
    ensures
        r.0@ == spec_hkdf_expand_label(secret@, label@, seq![], 12),
        r.1@ <= c_expand_label(label@.len(), 0, 12) + 12,
{
    hide(c_expand_label);
    hide(c_label_1);
    proof {
        lemma_expand_work(label@.len() as nat, 12);
    }
    let (mut v, Ghost(we)) = label_1(secret, label, 12);
    assert(seq![] =~= Seq::<u8>::empty());
    let mut r = [0u8; 12];
    let mut i: usize = 0;
    while i < 12
        invariant
            i <= 12,
            forall|j: int| 0 <= j < i ==> r@[j] == v@[j],
        decreases 12 - i,
    {
        r[i] = v[i];
        i += 1;
    }
    assert(r@ =~= v@.take(12));
    wipe32(&mut v);
    assert(v@ == zeroed(32));
    (r, Ghost(we + 12 + 32))
}

#[ct::secret(secret)]
pub fn packet_keys(secret: &[u8; 32]) -> (r: PacketKeys)
    ensures
        r@ == rfc_packet_keys(secret@),
{
    packet_keys_w(secret).0
}

#[ct::secret(dcid)]
pub fn initial_keys(dcid: &[u8], Tracked(rm): Tracked<&mut Room>) -> (r: KeyPair)
    requires
        old(rm).bytes() >= A_INITIAL,
        dcid@.len() <= quic::codes::MAX_CID_LEN,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (A_INITIAL),
        r@ == rfc_initial_keys(dcid@),
{
    initial_keys_w(dcid, Tracked(rm)).0
}

/// `packet_keys`' work (AEAD-COST): three HKDF-Expand-Label calls of one output block each, their copies and the
/// wipes of what was copied.
pub open spec fn x_packet_keys() -> nat {
    0x1000
}

/// `initial_keys`' work for a `d`-octet connection ID: HKDF-Extract over it, two HKDF-Expand-Label to 32 octets and
/// two `packet_keys`.
pub open spec fn x_initial_keys(d: nat) -> nat {
    3 * d + 0x4000
}

proof fn lemma_expand_consts()
    ensures
        c_expand_label(8, 0, 16) + 16 <= 1300,
        c_expand_label(7, 0, 12) + 12 <= 1300,
        c_expand_label(7, 0, 16) + 16 <= 1300,
        c_expand_label(9, 0, 32) + 32 <= 1300,
        c_expand_label(7, 0, 32) + 32 <= 1300,
{
    assert(c_expand_label(7, 0, 32) + 32 <= 1300) by (compute);
    assert(c_expand_label(8, 0, 16) == 1243) by (compute);
    assert(c_expand_label(7, 0, 12) == 1232) by (compute);
    assert(c_expand_label(7, 0, 16) == 1236) by (compute);
    assert(c_expand_label(9, 0, 32) == 1266) by (compute);
}

/// `packet_keys`, with its work.
#[ct::secret(secret)]
pub fn packet_keys_w(secret: &[u8; 32]) -> (r: (PacketKeys, Ghost<nat>))
    ensures
        r.0@ == rfc_packet_keys(secret@),
        r.1@ <= x_packet_keys(),
{
    hide(spec_hkdf_expand_label);
    hide(c_expand_label);
    proof {
        lemma_expand_consts();
    }
    let (key, Ghost(w1)) = expand_16(secret, &LABEL_QUIC_KEY);
    let (iv, Ghost(w2)) = expand_12(secret, &LABEL_QUIC_IV);
    let (hp, Ghost(w3)) = expand_16(secret, &LABEL_QUIC_HP);
    (PacketKeys { key, iv, hp }, Ghost(w1 + w2 + w3))
}

/// `initial_keys`, with its work.
#[ct::secret(dcid)]
pub fn initial_keys_w(dcid: &[u8], Tracked(rm): Tracked<&mut Room>) -> (r: (KeyPair, Ghost<nat>))
    requires
        old(rm).bytes() >= A_INITIAL,
        dcid@.len() <= quic::codes::MAX_CID_LEN,
    ensures
        final(rm).bytes() >= old(rm).bytes() - (A_INITIAL),
        r.0@ == rfc_initial_keys(dcid@),
        r.1@ <= x_initial_keys(dcid@.len()),
{
    hide(spec_hkdf_expand_label);
    hide(c_expand_label);
    proof {
        lemma_expand_consts();
    }
    let (mut init, Ghost(wx)) = hkdf_extract_work(&INITIAL_SALT, dcid);
    let e: Vec<u8> = Vec::new();
    assert(e@ =~= Seq::<u8>::empty());
    let (mut c, Ghost(wc)) = hkdf_expand_label_32_w(&init, &LABEL_CLIENT_IN, e.as_slice(), Tracked(rm));
    let (mut s, Ghost(ws)) = hkdf_expand_label_32_w(&init, &LABEL_SERVER_IN, e.as_slice(), Tracked(rm));
    let (rx, Ghost(wr)) = packet_keys_w(&c);
    let (tx, Ghost(wt)) = packet_keys_w(&s);
    wipe32(&mut init);
    wipe32(&mut c);
    wipe32(&mut s);
    assert(init@ == zeroed(32) && c@ == zeroed(32) && s@ == zeroed(32));
    (KeyPair { rx, tx }, Ghost(wx + wc + ws + wr + wt))
}

/// What `initial_keys_w` asks of the allocator: two HKDF-Expand-Label to 32 octets, each its HkdfLabel (19), the 32 octets and the
/// expansion's input (the HkdfLabel and 33). crypto and the ct roots take no `Budget`, so `initial_keys_b` reports the bytes; that
/// they are these is measured in tests/ask.rs, not proved (carryover mem-crypto-table). The packet keys and the next secrets are derived
/// on the stack (`label_1`) and ask for nothing.
pub const A_INITIAL: usize = 206;

/// `packet_keys` on the budget (AEAD-COST).
#[ct::secret(secret)]
pub fn packet_keys_b(secret: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: PacketKeys)
    requires
        old(bud).n() >= x_packet_keys(),
    ensures
        r@ == rfc_packet_keys(secret@),
        old(bud).n() - final(bud).n() <= x_packet_keys(),
        final(bud).asked() <= old(bud).asked(),
{
    let (r, Ghost(w)) = packet_keys_w(secret);
    tick(Tracked(bud), 0x1000);
    assert(w <= 0x1000);
    r
}

/// A level's key pair from the traffic secrets TLS hands over, the server's view (a CT root): it receives under the
/// client's secret and sends under its own. `QuicServerG` installs the result.
#[ct::secret(client, server)]
pub fn key_pair_b(client: &[u8; 32], server: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: KeyPair)
    requires
        old(bud).n() >= 2 * x_packet_keys(),
    ensures
        r@ == (SpecKeyPair { rx: rfc_packet_keys(client@), tx: rfc_packet_keys(server@) }),
        old(bud).n() - final(bud).n() <= 2 * x_packet_keys(),
        final(bud).asked() <= old(bud).asked(),
{
    let rx = packet_keys_b(client, Tracked(bud));
    let tx = packet_keys_b(server, Tracked(bud));
    KeyPair { rx, tx }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# secret_<n+1> = HKDF-Expand-Label(secret_<n>, "quic ku",
//#                                  "", Hash.length)
/// The next generation of a 1-RTT secret (RFC 9001 §6.1).
pub open spec fn rfc_next_secret(s: Seq<u8>) -> Seq<u8> {
    spec_hkdf_expand_label(s, LABEL_QUIC_KU@, seq![], 32)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# The header protection key is not updated.
/// The packet keys of an updated `secret`: its key and IV, and the header protection key `hp` kept (RFC 9001 §6.1).
pub open spec fn rfc_next_keys(secret: Seq<u8>, hp: Seq<u8>) -> SpecKeys {
    SpecKeys { hp, ..rfc_packet_keys(secret) }
}

/// `next_secret`'s work: one HKDF-Expand-Label of one 32-octet block and its copy.
pub open spec fn x_next_secret() -> nat {
    1300
}

/// `rfc_next_secret` on the budget.
#[ct::secret(s)]
pub fn next_secret(s: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= x_next_secret(),
    ensures
        r@ == rfc_next_secret(s@),
        old(bud).n() - final(bud).n() <= x_next_secret(),
        final(bud).asked() <= old(bud).asked(),
{
    // four SHA-256 blocks, the pads and the wipes (`c_label_1`)
    tick(Tracked(bud), 1300);
    let (r, Ghost(w)) = label_1(s, &LABEL_QUIC_KU, 32);
    assert(w <= 1300);
    assert(r@ =~= r@.take(32));
    r
}

/// `rfc_next_keys` on the budget: `packet_keys`' key and IV, the header protection key `hp` kept.
#[ct::secret(secret, hp)]
pub fn next_keys(secret: &[u8; 32], hp: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (r: PacketKeys)
    requires
        old(bud).n() >= x_packet_keys(),
    ensures
        r@ == rfc_next_keys(secret@, hp@),
        old(bud).n() - final(bud).n() <= x_packet_keys(),
        final(bud).asked() <= old(bud).asked(),
{
    let mut k = packet_keys_b(secret, Tracked(bud));
    // the header protection key derived beside them is not used (RFC 9001 §6.1): the kept one overwrites it
    k.hp = *hp;
    k
}

/// `initial_keys` on the budget (AEAD-COST).
#[ct::secret(dcid)]
pub fn initial_keys_b(dcid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: KeyPair)
    requires
        dcid@.len() <= quic::codes::MAX_CID_LEN,
        old(bud).n() >= x_initial_keys(dcid@.len()),
    ensures
        r@ == rfc_initial_keys(dcid@),
        old(bud).n() - final(bud).n() <= x_initial_keys(dcid@.len()),
        final(bud).asked() <= old(bud).asked() + A_INITIAL,
{
    let tracked mut rm;
    proof {
        rm = Budget::room(bud, A_INITIAL as nat);
    }
    let (r, Ghost(w)) = initial_keys_w(dcid, Tracked(&mut rm));
    // dcid is at most MAX_CID_LEN (20) octets
    tick(Tracked(bud), 3 * (dcid.len() as u64) + 0x4000);
    assert(w <= 3 * dcid@.len() + 0x4000);
    r
}

} // verus!
