//! What one call of `TlsApi` may ask of the allocator, in bytes (row mem-turn-peak; docs/areas/cl-mem0.md). The clauses and
//! `sized()` are those of `h3::api_spec::mem_ask`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;

verus! {

/// The sizes rustc gives tls's types, each checked below.
pub closed spec fn sized() -> bool {
    slot_bytes::<crate::flight::TlsEvent>() <= 32
}

pub proof fn lemma_sized()
    requires
        sized(),
    ensures
        slot_bytes::<crate::flight::TlsEvent>() <= 32,
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    byteq::capvec::lemma_slot_bytes();
}

/// `new` on `n` bytes of transport parameters.
pub open spec fn m_tls_new(n: nat) -> nat {
    0x4000 + 4 * n
}

/// `on_crypto` on `n` bytes. The constant holds the flight (a chain of at most `MAX_CERT_CHAIN` = 65,536 bytes, copied a few
/// times), the ClientHello's bitmap (135,168) and one signature.
pub open spec fn m_tls_on_crypto(n: nat) -> nat {
    0x40_0000 + 32 * n
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::flight::TlsEvent>>() <= 32);
