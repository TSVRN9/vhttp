//! What one call of `TlsApi` may ask of the allocator, in bytes (row mem-turn-peak). The clauses and
//! `sized()` are those of `h3::api_spec::mem_ask`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use byteq::capvec::x_slot_bytes;

verus! {

/// The sizes rustc gives tls's types, each checked below.
pub closed spec fn sized() -> bool {
    &&& slot_bytes::<crate::flight::TlsEvent>() <= 32
    &&& vstd::layout::size_of::<crate::flight::Traffic>() <= 64
}

/// `sized()` holds: the compiler is asked for each size, and the process does not start without it (`shell::host::program`). The
/// `const` assertions below say the same at build time, so no build of the server ever takes the other way.
pub fn sizes_ok() -> (r: bool)
    ensures
        r ==> sized(),
{
    x_slot_bytes::<crate::flight::TlsEvent>() <= 32
        && core::mem::size_of::<crate::flight::Traffic>() <= 64
}

pub proof fn lemma_sized()
    requires
        sized(),
    ensures
        slot_bytes::<crate::flight::TlsEvent>() <= 32,
        vstd::layout::size_of::<crate::flight::Traffic>() <= 64,
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    byteq::capvec::lemma_slot_bytes();
}

/// `new` on `n` bytes of transport parameters. The constant holds the two parsers: the first ClientHello's kept fields (65,536) and
/// two bitmaps of the extension types seen (8,192 each).
pub open spec fn m_tls_new(n: nat) -> nat {
    0x1_8000 + 4 * n
}

/// `on_crypto` on `n` bytes. The constant holds the event list and at most three messages of `ask::m_msg` (a flight: a chain of at most
/// `MAX_CERT_CHAIN` = 65,536 bytes and a CertificateVerify, each written twice, the client's parameters, one signature). The bytes
/// themselves are parsed in place and ask for nothing.
pub open spec fn m_tls_on_crypto(n: nat) -> nat {
    0x10_0000 + 4 * n
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::flight::TlsEvent>>() <= 32);
const _: () = assert!(core::mem::size_of::<crate::flight::Traffic>() <= 64);
