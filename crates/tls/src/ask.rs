//! What tls's fns ask of the allocator (row mem-turn-peak; docs/areas/cl-m6.md): the sizes behind `m_tls_new` and `m_tls_on_crypto`.
//! crypto, the key schedule and the signature take no `Budget`, as ct-check pins their signatures: the caller reports their bytes
//! by the constants here. That these are what the calls ask for is not proved (row mem-crypto-table);
//! crates/tls/tests/ask.rs counts each call's bytes under a counting allocator.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
#[cfg(verus_keep_ghost)]
use crate::flight::{Traffic, TlsEvent};
#[allow(unused_imports)]
use crate::{config::MAX_CERT_CHAIN, flight_s::SH_LEN};

verus! {

/// `hkdf_expand_label_32` over a label and a context of `c` octets together: the HkdfLabel (10 + c), the 32 octets, and
/// `hkdf_expand_work`'s input (the HkdfLabel and 33). Labels are at most 12 octets (`c hs traffic`), contexts 32.
pub const A_LABEL: usize = 173;

/// `handshake_secrets`: "derived", then the two traffic secrets.
pub const A_HS_SECRETS: usize = 3 * A_LABEL;

/// `verify_data`: the finished key.
pub const A_VERIFY: usize = A_LABEL;

/// `master_secret`: "derived".
pub const A_MASTER: usize = A_LABEL;

/// `app_secrets`: the two traffic secrets.
pub const A_APP: usize = 2 * A_LABEL;

/// `sign_cv`: the content (130), then the larger of RSA-PSS at a 4096-bit key (EMSA-PSS 2,050, RSASP1's six numbers of 512) and
/// ECDSA's DER signature (at most 72).
pub const A_SIGN: usize = 130 + 2050 + 6 * 512;

/// The bitmap of the extension types a parser has seen: 1,024 words.
pub const A_BITMAP: usize = 8192;

/// `new`'s two parsers.
pub const A_PARSERS: usize = crate::ch_parser::kept::KEPT_CAP + 2 * A_BITMAP;

/// The flight from the ServerHello to the signature: the handshake secrets and EncryptedExtensions.
pub open spec fn m_mid() -> nat {
    (A_HS_SECRETS + 1043) as nat
}

/// The flight after the signature: CertificateVerify (its signature at most 65,535), the Finished, the 1-RTT secrets, and the
/// Handshake data in one buffer.
pub open spec fn m_tail() -> nat {
    (2 * (8 + 0xffff + 36) + 2 * A_VERIFY + A_MASTER + A_APP + 1043 + MAX_CERT_CHAIN + 8) as nat
}

/// The flight's events: the client's parameters and two boxes of secrets.
pub open spec fn m_ev() -> nat {
    0x1_0000 + 2 * 64
}

/// One flight.
pub open spec fn m_flight() -> nat {
    (SH_LEN + m_mid() + A_SIGN + m_tail() + m_ev()) as nat
}

/// One completed message: a HelloRetryRequest (two buffers, 56 and 36) or a flight.
pub open spec fn m_msg() -> nat {
    m_flight() + 0x100
}

/// A buffer of `c` octets.
pub proof fn lemma_octets(c: nat)
    ensures
        c * slot_bytes::<u8>() == c,
{
    byteq::capvec::lemma_slot_bytes();
    assert(c * 1 == c) by (nonlinear_arith);
}

/// `k` messages, and one more.
pub proof fn lemma_msgs(k: nat)
    ensures
        (k + 1) * m_msg() == k * m_msg() + m_msg(),
        k <= 1 ==> k * m_msg() <= m_msg(),
        m_msg() <= 0x5_0000,
{
    assert((k + 1) * m_msg() == k * m_msg() + m_msg()) by (nonlinear_arith);
    if k <= 1 {
        assert(k * m_msg() <= m_msg()) by (nonlinear_arith)
            requires
                k <= 1,
        ;
    }
}

/// The events' slots and boxes, from `sized()`.
pub proof fn lemma_event_sizes()
    requires
        crate::api_spec::mem_ask::sized(),
    ensures
        slot_bytes::<TlsEvent>() <= 32,
        vstd::layout::size_of::<Traffic>() <= 64,
{
    crate::api_spec::mem_ask::lemma_sized();
}

} // verus!
